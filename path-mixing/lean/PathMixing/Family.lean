module

public import PathMixing.Bound

@[expose] public section
noncomputable section
namespace PathMixing
open Finset Complex
open scoped Classical ComplexConjugate

/-- Arbitrarily large odd composite moduli outside the three positive
cases K1 (prime, twice a prime, power of two) listed in Viren §1.
The witnesses are powers of 11 with exponent at least two. -/
theorem beyond_K1 (B : ℕ) :
    ∃ q : ℕ, B < q ∧ 3 ≤ q ∧ q.Coprime 210 ∧ ¬q.Prime ∧
      (∀ p : ℕ, q ≠ 2*p) ∧ (∀ r : ℕ, q ≠ 2^r) ∧ UniformPath (q-1) := by
  let q := 11^(B+2)
  have hc : Nat.Coprime q 210 := Nat.Coprime.pow_left _ (by decide : Nat.Coprime 11 210)
  have hdiv : 11 ∣ q := dvd_pow_self _ (by omega)
  have hbig : 121 ≤ q := Nat.pow_le_pow_right (by decide : 0 < 11) (show 2 ≤ B+2 by omega)
  have hB : B < q := by
    have H := Nat.lt_pow_self (n := B+2) (by decide : 1 < 11)
    exact lt_trans (by omega) H
  have hq : 3 ≤ q := by omega
  refine ⟨q, hB, hq, hc, ?_, ?_, ?_, uniform_of_coprime q hq hc⟩
  · intro hp
    have := (Nat.dvd_prime hp).mp hdiv
    omega
  · intro p h
    have hh := (hc.of_dvd_right (by decide : 2 ∣ 210)).odd_of_right
    obtain ⟨a, ha⟩ := hh
    omega
  · intro r h
    rw [h] at hdiv
    exact absurd ((by decide : Nat.Prime 11).dvd_of_dvd_pow hdiv) (by decide)

end PathMixing
