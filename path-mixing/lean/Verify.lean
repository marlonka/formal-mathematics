import PathMixing

/-!
Statement check. Only the proof term of checked_statement refers to the project.
The adjacency matrix and the complete conclusion are given again from scratch.
-/

open Complex
set_option autoImplicit false

theorem checked_statement (q : ℕ) (hq : 3 ≤ q) (hc : Nat.Coprime q 210) :
    let N := q - 1
    let A : Matrix (Fin N) (Fin N) ℂ :=
      Matrix.of fun a b => if a.val + 1 = b.val ∨ b.val + 1 = a.val then 1 else 0
    ∃ (k : ℕ) (t : Fin k → ℕ) (p : Fin k → ℝ),
      0 < k ∧ k ≤ N ^ 2 / 4 + 1 ∧ Function.Injective t ∧
      (∀ j, 0 < t j) ∧ (∀ j, 0 < p j) ∧ (∑ j, p j) = 1 ∧
      ∀ a b : Fin N, ∑ j, p j * ‖(NormedSpace.exp (((t j : ℂ) * I) • A)) a b‖ ^ 2 =
        1 / (N : ℝ) :=
  PathMixing.uniform_path_mixing_bounded q hq hc

-- A prime square, a product of distinct primes and a prime cube.
example : PathMixing.UniformPath 120 := PathMixing.uniform_of_coprime 121 (by decide) (by decide)
example : PathMixing.UniformPath 142 := PathMixing.uniform_of_coprime 143 (by decide) (by decide)
example : PathMixing.UniformPath 1330 := PathMixing.uniform_of_coprime 1331 (by decide) (by decide)
example : 120 ^ 2 / 4 + 1 = (3601 : ℕ) := by decide
-- Failure of a sufficient condition gives no non-existence result.
example : ¬Nat.Coprime 9 210 := by decide

#check checked_statement
#check PathMixing.beyond_K1
#print axioms PathMixing.uniform_path_mixing_bounded
#print axioms PathMixing.beyond_K1
#print axioms checked_statement

/-- info: 'PathMixing.uniform_path_mixing_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PathMixing.uniform_path_mixing_bounded

/-- info: 'checked_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checked_statement

/-- info: 'PathMixing.beyond_K1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PathMixing.beyond_K1
