module

public import PathMixing.Projectors

@[expose] public section
noncomputable section
namespace PathMixing
open Finset Complex
open scoped Classical ComplexConjugate

variable {m : ℕ} {l : Fin m → ℂ} {μ : Law} {x y : ℂ}

def combine (l w : Fin m → ℂ) : Signal := ∑ i, w i • phase l i

def rebuild (l w : Fin m → ℂ) (e : ℂ) : Signal :=
  combine l w + e • star (combine l w)

lemma Law.avg_star (μ : Law) (F : Signal) : μ.avg (star F) = conj (μ.avg F) := by
  simp [Law.avg_def]

lemma avg_complex (μ : Law) (F : Signal) (h : μ.avg (F*F) = 0)
    {e : ℂ} (he : conj e = e) (he2 : e^2 = 1) :
    μ.avg ((F + e • star F) * star (F + e • star F)) = 2 * μ.avg (F * star F) := by
  have hc : μ.avg (star F * star F) = 0 := by
    rw [← star_mul, Law.avg_star, h, map_zero]
  have he' : star e = e := he
  simp only [star_add, star_smul, he', star_star, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, map_add, map_smul, smul_eq_mul, h, hc,
    mul_comm (star F) F]
  linear_combination μ.avg (F * star F) * he2

lemma avg_combine (hr : ∀ i, conj (l i) = l i)
    (hz : ∀ i j, μ.avg (phase l i * phase l j) = 0)
    (hc : ∀ i j, i ≠ j → μ.avg (phase l i * star (phase l j)) = -1/(2*(m:ℂ)))
    {w : Fin m → ℂ} (hw : ∀ i, conj (w i) = w i) {e : ℂ} (he : conj e = e) (he2 : e^2 = 1) :
    μ.avg (rebuild l w e * star (rebuild l w e)) =
      2 * ((1 + 1/(2*(m:ℂ))) * ∑ i, w i ^ 2 - 1/(2*(m:ℂ)) * (∑ i, w i)^2) := by
  have h0 : μ.avg (combine l w * combine l w) = 0 := by
    simp [combine, sum_mul_sum, hz]
  have hw' (i : Fin m) : star (w i) = w i := hw i
  have hentry (i j : Fin m) :
      w j * (w i * μ.avg (phase l i * star (phase l j))) =
        (if j = i then (1 + 1/(2*(m:ℂ))) * w i^2 else 0) - 1/(2*(m:ℂ)) * (w i * w j) := by
    split
    · subst j
      rw [phase_mul_star l hr, Law.avg_one]
      ring
    · next h => rw [hc _ _ (Ne.symm h)]; ring
  rw [rebuild, avg_complex μ _ h0 he he2]
  simp only [combine, star_sum, star_smul, hw', sum_mul_sum, smul_mul_assoc, mul_smul_comm,
    map_sum, map_smul, smul_eq_mul, hentry, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
  simp only [← mul_sum, ← sum_mul, pow_two]

lemma mark_disjoint (hx : x^(2*m+1) = 1) (hy : y^(2*m+1) = 1) (hx1 : x ≠ 1)
    (h : x / y = 1) : x*y ≠ 1 := by
  have hxy := (div_eq_one_iff_eq (root_ne (by omega) hy)).mp h
  subst y
  intro h2
  rw [← pow_two] at h2
  rw [pow_succ, pow_mul, h2, one_pow, one_mul] at hx
  exact hx1 hx

theorem average_entry (hm : 0 < m) (hr : ∀ i, conj (l i) = l i)
    (hz : ∀ i j, μ.avg (phase l i * phase l j) = 0)
    (hc : ∀ i j, i ≠ j → μ.avg (phase l i * star (phase l j)) = -1/(2*(m:ℂ)))
    (hx : x^(2*m+1) = 1) (hy : y^(2*m+1) = 1) (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (hux : ‖x‖ = 1) (huy : ‖y‖ = 1) {e : ℂ} (he : conj e = e) (he2 : e^2 = 1) :
    let U := rebuild l (W x y) e
    μ.avg (U * star U) = 1 / (2*(m:ℂ)) := by
  intro U
  have hn := orderC_ne m
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold U
  rw [avg_combine hr hz hc (W_real hux huy) he he2, sum_W hx hy, sum_W_sq hx hy hx1 hy1]
  have dis := mark_disjoint hx hy hx1
  unfold mark
  split_ifs with h₁ h₂
  · exact (dis h₁ h₂).elim
  all_goals field_simp; unfold orderC; ring

lemma probability_of_average (μ : Law) (U : Signal) (d : ℝ)
    (h : μ.avg (U * star U) = (d:ℂ)) :
    ∑ i, μ.p i * ‖U (μ.t i)‖^2 = d := by
  have he := congrArg Complex.re h
  simp only [Law.avg_def, Pi.mul_apply, Pi.star_apply, Complex.star_def, mul_conj,
    normSq_eq_norm_sq, ← ofReal_mul, ← ofReal_sum, ofReal_re] at he
  exact he

end PathMixing
