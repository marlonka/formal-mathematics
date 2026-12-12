# Formal mathematics

Research papers and their machine-checked proofs, maintained by [Marlon Kaulich](https://github.com/marlonka). Each project keeps its manuscript, formal statement and reproducibility instructions together.

## Uniform average mixing on paths at positive integer times

**[Read the paper](path-mixing/paper/path-mixing.pdf)** · [Check the theorem](path-mixing/lean/Verify.lean) · [Reproduce the proof](path-mixing/README.md) · [Release](https://github.com/marlonka/formal-mathematics/releases/tag/path-mixing-v1.0.0)

Consider a quantum walk on a line of $N$ vertices. Can one choose a random measurement time so that every vertex has the same chance of being observed, regardless of where the walk started?

For $N\ge 2$ with $\gcd(N+1,210)=1$, the answer is yes. A single distribution on at most $N^2/4+1$ distinct positive integer times works for all initial vertices. For example, on **120 vertices** the bound is **3,601 times**. The result proves existence, with no bound on how large those times must be.

This gives an infinite family outside the positive cases (K1) in [Viren, Section 7](https://arxiv.org/pdf/2612.12347v2#page=12). The full classification in Conjecture 1.5 remains beyond the scope of this paper.

**Status.** Research preprint, with the main theorem formalized in Lean 4.37.0-rc2. [Build history](https://github.com/marlonka/formal-mathematics/actions/workflows/path-mixing.yml) and [local verification transcript](path-mixing/verification.txt) are available for inspection. No peer review or priority determination is claimed.

**Credit.** Marlon Kaulich initiated the project. OpenAI Codex contributed the mathematical argument, formalization, verification and manuscript drafting. See the [contribution statement](path-mixing/README.md#contributions-and-citation) and [citation metadata](CITATION.cff).

**Licensing.** The code, scripts and repository documentation are covered by [Apache 2.0](LICENSE). The manuscript and its LaTeX source are covered by [CC BY 4.0](path-mixing/paper/LICENSE). Upstream dependencies retain their own licenses.
