module

public import PathMixing.Path

@[expose] public section
noncomputable section
namespace PathMixing
open Finset Complex
open scoped Classical ComplexConjugate

variable {m : ℕ} {ζ : ℂ}

lemma walk_expansion (h : IsPrimitiveRoot ζ (2*m+1)) (t : ℕ) :
    walk (2*m) t = ∑ i : Fin m,
      (phase (eig ζ) i t • projector ζ 1 i +
        conj (phase (eig ζ) i t) • projector ζ (-1) i) := by
  calc
    _ = walk (2*m) t * ∑ i : Fin m, (projector ζ 1 i + projector ζ (-1) i) := by
      rw [full_basis h, mul_one]
    _ = _ := by
      rw [Matrix.mul_sum]
      apply sum_congr rfl
      intro i _
      have hp : phase (eig ζ) i t = exp (t * I * (1 * eig ζ i)) := by
        rw [phase, wave, ← exp_natCast_mul]
        congr 1
        ring
      have hn : conj (phase (eig ζ) i t) = exp (t * I * (-1 * eig ζ i)) := by
        rw [hp, ← exp_conj]
        simp [eig_real h]
      rw [mul_add, evolution h 1 (by simp), evolution h (-1) (by norm_num), hn, hp]

lemma walk_entry (h : IsPrimitiveRoot ζ (2*m+1)) (a b : Fin (2*m)) :
    (fun t => walk (2*m) t a b) =
      rebuild (eig (m := m) ζ) (W (root ζ a) (root ζ b)) (paritySign a b) := by
  funext t
  rw [walk_expansion h t, Matrix.sum_apply]
  have hw (i : Fin m) : conj (W (root ζ a) (root ζ b) i) = W (root ζ a) (root ζ b) i :=
    W_real (vertex_unit h a) (vertex_unit h b) _
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, projector_entry, one_pow, one_mul,
    rebuild, combine, Pi.add_apply, Pi.smul_apply, Pi.star_apply, Finset.sum_apply, Complex.star_def,
    map_sum, map_mul, hw, mul_sum, ← sum_add_distrib, paritySign]
  apply sum_congr rfl
  intro i _
  ring

/-- A single law works simultaneously for every initial and final vertex. -/
def UniformPath (N : ℕ) : Prop :=
  ∃ μ : Law, ∀ a b : Fin N, ∑ i, μ.p i * ‖walk N (μ.t i) a b‖^2 = 1 / (N:ℝ)

theorem mixing_odd (hm : 2 ≤ m) (hr : Rough (2*m+1)) : UniformPath (2*m) := by
  let ζ := exp (2 * Real.pi * I / (2*m+1 : ℕ))
  have h : IsPrimitiveRoot ζ (2*m+1) := Complex.isPrimitiveRoot_exp _ (by omega)
  obtain ⟨μ, hz, hc⟩ := moment_law (eig ζ) (eig_real h) (eig_integral h) (eig_free h hr)
    (by rw [Fintype.card_fin]; exact hm)
  rw [Fintype.card_fin] at hc
  refine ⟨μ, fun a b => ?_⟩
  apply probability_of_average μ (fun t => walk (2*m) t a b)
  rw [walk_entry h a b]
  simpa only [ofReal_div, ofReal_one, ofReal_mul, ofReal_ofNat, ofReal_natCast, Nat.cast_mul, Nat.cast_ofNat] using
    average_entry (by omega) (eig_real h) hz hc (root_pow h a) (root_pow h b) (vertex_ne h a)
      (vertex_ne h b) (vertex_unit h a) (vertex_unit h b) (sign_real a b) (sign_sq a b)

theorem uniform_of_coprime (q : ℕ) (hq : 3 ≤ q) (hc : Nat.Coprime q 210) :
    UniformPath (q-1) := by
  have hr := rough_of_coprime hc
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show q ≠ 1 by omega)
  have hl := (hr p hp hd).trans (Nat.le_of_dvd (by omega) hd)
  obtain ⟨m, hm⟩ := (hc.of_dvd_right (show 2 ∣ 210 by decide)).odd_of_right
  rw [hm, Nat.add_sub_cancel]
  rw [hm] at hr
  exact mixing_odd (by omega) hr

/-- Main theorem, with the probability law and the matrix exponential
written out explicitly. Positive integer times may repeat. -/
theorem uniform_path_mixing (q : ℕ) (hq : 3 ≤ q) (hc : Nat.Coprime q 210) :
    ∃ (k : ℕ) (t : Fin k → ℕ) (p : Fin k → ℝ),
      (∀ j, 0 < t j) ∧ (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1 ∧
      ∀ a b : Fin (q-1),
        ∑ j, p j * ‖(NormedSpace.exp (((t j : ℂ) * I) • pathAdj (q-1))) a b‖^2 =
          1 / ((q-1 : ℕ) : ℝ) := by
  obtain ⟨μ, hμ⟩ := uniform_of_coprime q hq hc
  let e := (Fintype.equivFin μ.Ω).symm
  refine ⟨Fintype.card μ.Ω, μ.t ∘ e, μ.p ∘ e, fun j => μ.pos _, fun j => μ.nonneg _,
    (Equiv.sum_comp e μ.p).trans μ.total, fun a b => ?_⟩
  exact (Equiv.sum_comp e (fun i => μ.p i * ‖walk (q-1) (μ.t i) a b‖^2)).trans (hμ a b)

end PathMixing
