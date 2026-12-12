module

public import PathMixing.Preserve

@[expose] public section
noncomputable section
namespace PathMixing
open Finset Complex
open scoped Classical ComplexConjugate

/-- Compression works for any even path that admits a finite law, independently
of how that law was obtained. It preserves all the transition probabilities. -/
theorem compress_path {N : ℕ} (hN : Even N) (μ : Law) :
    ∃ ν : Law, Fintype.card ν.Ω ≤ N^2 / 4 + 1 ∧ Function.Injective ν.t ∧
      (∀ i, 0 < ν.p i) ∧ ∀ a b : Fin N,
        ∑ i, ν.p i * ‖walk N (ν.t i) a b‖^2 = ∑ i, μ.p i * ‖walk N (μ.t i) a b‖^2 := by
  obtain ⟨m, hm⟩ := hN
  rw [← two_mul] at hm
  subst N
  let ζ := exp (2 * Real.pi * I / (2*m+1 : ℕ))
  have h : IsPrimitiveRoot ζ (2*m+1) := Complex.isPrimitiveRoot_exp _ (by omega)
  obtain ⟨ν, hc, hi, hp, ht⟩ := compress (feature (eig (m := m) ζ)) μ
  refine ⟨ν, ?_, hi, hp, same_walk h ht⟩
  rw [Nat.mul_pow, show 2^2 = (4:ℕ) by decide, Nat.mul_div_cancel_left _ (by decide)]
  simpa [pow_two] using hc

/-- Bounded, strictly positive, distinct-time version of the main result.
The bound counts times, not their magnitude. -/
theorem uniform_path_mixing_bounded (q : ℕ) (hq : 3 ≤ q) (hc : Nat.Coprime q 210) :
    ∃ (k : ℕ) (t : Fin k → ℕ) (p : Fin k → ℝ),
      0 < k ∧ k ≤ (q-1)^2 / 4 + 1 ∧ Function.Injective t ∧
      (∀ j, 0 < t j) ∧ (∀ j, 0 < p j) ∧ (∑ j, p j) = 1 ∧
      ∀ a b : Fin (q-1),
        ∑ j, p j * ‖(NormedSpace.exp (((t j : ℂ) * I) • pathAdj (q-1))) a b‖^2 =
          1 / ((q-1 : ℕ) : ℝ) := by
  obtain ⟨μ, hμ⟩ := uniform_of_coprime q hq hc
  have he : Even (q-1) := by
    obtain ⟨m, hm⟩ := (hc.of_dvd_right (show 2 ∣ 210 by decide)).odd_of_right
    exact ⟨m, by omega⟩
  obtain ⟨ν, hb, hi, hp, ht⟩ := compress_path he μ
  let e := (Fintype.equivFin ν.Ω).symm
  have hk : 0 < Fintype.card ν.Ω := by
    by_contra! h
    have hh := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    have h1 := ν.total
    simp at h1
  refine ⟨Fintype.card ν.Ω, ν.t ∘ e, ν.p ∘ e, hk, hb, hi.comp e.injective, fun j => ν.pos _,
    fun j => hp _, (Equiv.sum_comp e ν.p).trans ν.total, fun a b => ?_⟩
  exact (Equiv.sum_comp e (fun i => ν.p i * ‖walk (q-1) (ν.t i) a b‖^2)).trans
    ((ht a b).trans (hμ a b))

end PathMixing
