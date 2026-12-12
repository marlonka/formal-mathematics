#!/usr/bin/env bash
# Run from any directory. Requires the pinned Lean release, Bash and Git.
set -euo pipefail
cd "$(dirname "$0")"

version="$(lean --version)"
echo "$version"
[[ "$version" == *"version 4.37.0-rc2,"*"97c12b4b3a30da846df0acb6ea9bedffa21428ea"* ]] || {
  echo "Expected the Lean version in lean-toolchain." >&2
  exit 1
}
# Fetch only the transitive closure of our Mathlib imports.
lake exe cache get \
  Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic \
  Mathlib.Analysis.Complex.IsIntegral Mathlib.Analysis.Matrix.Normed \
  Mathlib.Analysis.Normed.Algebra.MatrixExponential \
  Mathlib.NumberTheory.Transcendental.Lindemann.Basic \
  Mathlib.NumberTheory.Cyclotomic.Gal Mathlib.Tactic
rev="$(git -C .lake/packages/mathlib rev-parse HEAD)"
echo "Mathlib $rev"
[[ "$rev" == "0c200c9b54fe785fbaeea52be8f47c60245788bc" ]] || {
  echo "Unexpected Mathlib revision." >&2
  exit 1
}
lake --wfail build
lake env lean -DwarningAsError=true Verify.lean
echo "PathMixing verification passed."
