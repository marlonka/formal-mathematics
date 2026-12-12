# Uniform average mixing on paths at positive integer times

[Marlon Kaulich](https://github.com/marlonka) · December 2026 · Research preprint

[Paper](paper/path-mixing.pdf) · [LaTeX source](paper/path-mixing.tex) · [Formal statement](lean/Verify.lean) · [Verification transcript](verification.txt) · [BibTeX](CITATION.bib)

## The theorem

Let $q\ge 3$ be an integer with $\gcd(q,210)=1$, let $N=q-1$, and let $A$ be the adjacency matrix of the unweighted, undirected path on $N$ vertices. There exist $1\le k\le N^2/4+1$ distinct positive integers $t_j$ and positive real numbers $p_j$ summing to one such that, simultaneously for every pair of vertices $a,b$,

$$
\sum_{j=1}^k p_j \left|\left(\exp(\mathrm{i}t_j A)\right)_{ab}\right|^2=\frac1N.
$$

The same times and weights must work for all pairs. The theorem supplies an existence bound, not a list of times, a minimum support size or a time horizon.

[Kang](https://arxiv.org/abs/2609.14463v1) obtained positive cases for $q$ prime, twice a prime, or a power of two. [Viren](https://arxiv.org/abs/2612.12347v2) calls these cases (K1) and asks for a uniform construction beyond them. Our theorem includes $q=11^r$ for every $r\ge 2$ and $q=11\cdot13$, for example. It does not settle the general conjecture. When $q=65$, the coprimality assumption fails and the theorem says nothing about the path on 64 vertices.

## Check the statement first

[Verify.lean](lean/Verify.lean) restates the theorem using the matrix entries and Mathlib's matrix exponential. The proof term refers to [`uniform_path_mixing_bounded`](lean/PathMixing/Bound.lean). This makes the quantifier order, normalization, graph and time domain visible without reading the whole development. [`beyond_K1`](lean/PathMixing/Family.lean) proves that the family contains arbitrarily large moduli outside all three classes in (K1).

The Lean proof starts at the matrix exponential. It assumes no external spectral or arithmetic lemma from either preprint. The checked declarations depend on `propext`, `Classical.choice` and `Quot.sound`. A change to the expected axiom lists fails the checks in `Verify.lean`. The kernel checks the formal statements. Prose, references and scientific priority require separate review.

## Reproduce the build

Install Git and [elan](https://github.com/leanprover/elan). Allow several GB of free disk space. The first run downloads the specified Lean release, dependencies and the relevant Mathlib cache. Use a short checkout path on Windows.

```sh
git clone --branch path-mixing-v1.0.0 https://github.com/marlonka/formal-mathematics.git
cd formal-mathematics/path-mixing/lean
```

Run `bash check.sh` on Linux or macOS. On Windows run the following in PowerShell.

```powershell
powershell.exe -NoProfile -File .\Check.ps1 -Fresh
```

Both scripts check the toolchain and Mathlib revision and build with warnings treated as errors. With dependencies already installed, the essential commands from `path-mixing/lean` are

```sh
lake --wfail build
lake env lean -DwarningAsError=true Verify.lean
```

The toolchain is [Lean 4.37.0-rc2](https://github.com/leanprover/lean4/releases/tag/v4.37.0-rc2). The [manifest](lean/lake-manifest.json) pins [Mathlib](https://github.com/leanprover-community/mathlib4/tree/0c200c9b54fe785fbaeea52be8f47c60245788bc) and its dependencies. Running `lake update` may change those versions.

### Replay the exported proof

On Windows, `powershell.exe -NoProfile -File .\Check.ps1 -Kernels` builds the project and runs the six bundled checks on the exported declarations. [CheckExport.ps1](lean/CheckExport.ps1) shows the exact invocations. On Linux, to export and replay with Lean's default kernel, run

```sh
lake env leanexport PathMixing -- PathMixing.uniform_path_mixing_bounded PathMixing.beyond_K1 > proof.ndjson
leanchecker --from-export proof.ndjson
```

On Linux with working Bubblewrap, `lake check --from-export=proof.ndjson --paranoid` also runs the additional checkers. The recorded Windows run used direct checker calls without the Linux sandbox. It tested the default Lean kernel, the paranoid build, lean4lean, nanoda, con-leche and con-ron. The six programs do not represent six independent implementations of the Lean kernel.

The [release](https://github.com/marlonka/formal-mathematics/releases/tag/path-mixing-v1.0.0) includes a compressed export of both theorems with their dependency closure. Unzip it before replay. Its uncompressed SHA-256 is `a9404ed9e051403092338800e8fe14bec3e079e0216429a69c4233974545f648`. Checking a downloaded export alone does not establish that it came from these source files. Rebuild and compare with the statement check above.

## From the paper to Lean

Write $N=2m$. A relation among at most ten eigenvalue terms would yield a forbidden even-sized support among at most twenty roots of unity. This makes it possible to integrate the phase monomials needed by the proof exactly using only positive integer times. The reweighting polynomial uses eight phase factors. The two remaining factors test the desired correlations. Linear dependence then reduces the support to at most $m^2+1$.

| Paper | Formal development | Main declarations |
| --- | --- | --- |
| Section 2, spectral reduction | [Projectors](lean/PathMixing/Projectors.lean), [Path](lean/PathMixing/Path.lean), [Average](lean/PathMixing/Average.lean), [Mixing](lean/PathMixing/Mixing.lean) | `full_basis`, `walk_entry`, `average_entry` |
| Section 3, short relations | [Roots](lean/PathMixing/Roots.lean), [Sparse](lean/PathMixing/Sparse.lean), [Spectrum](lean/PathMixing/Spectrum.lean) | `sparse_roots`, `eig_free` |
| Section 4, exact sampling | [Sampling](lean/PathMixing/Sampling.lean), [Fourier](lean/PathMixing/Fourier.lean), [Expand](lean/PathMixing/Expand.lean) | `exact_quadrature`, `exact_exists` |
| Sections 4–5, moment calculation | [Moments](lean/PathMixing/Moments.lean), [Symmetry](lean/PathMixing/Symmetry.lean), [Density](lean/PathMixing/Density.lean) | `moments`, `corr_identity`, `moment_law` |
| Section 6, support reduction | [Compress](lean/PathMixing/Compress.lean), [Preserve](lean/PathMixing/Preserve.lean), [Bound](lean/PathMixing/Bound.lean) | `compress_path`, `uniform_path_mixing_bounded` |

## Build the paper

From `path-mixing/paper` run `tectonic path-mixing.tex` with [Tectonic 0.17.0](https://github.com/tectonic-typesetting/tectonic/releases/tag/tectonic%400.17.0). The bibliography is in the source. The build may download TeX packages. The [workflow](../.github/workflows/path-mixing.yml) uses a fresh output directory.

## Contributions and citation

Marlon Kaulich initiated the investigation, requested a checkable Lean proof and directed the public release. OpenAI Codex was the AI research assistant. It developed the argument, formalized it, ran verification, drafted the paper and prepared the repository. Kaulich used the name “GPT 6.3 Astra” for the session. This is a user-supplied label, not a verified model identifier. The byline and citation credit the human author and the manuscript discloses the AI contribution.

Please cite the [preprint](CITATION.bib) and specify the release tag or commit if you use the formalization. Mathematical corrections and reproducibility reports are welcome through [GitHub Issues](https://github.com/marlonka/formal-mathematics/issues).

The [paper and LaTeX source](paper/LICENSE) are licensed under CC BY 4.0. The [code and documentation](../LICENSE) are licensed under Apache 2.0.
