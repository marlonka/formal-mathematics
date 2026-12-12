module

public import PathMixing.Compress
public import PathMixing.Mixing

@[expose] public section
noncomputable section
namespace PathMixing
open Finset Complex
open scoped Classical ComplexConjugate

/-- Twice the expected real part, retained in the complex field. -/
def symMean (μ : Law) (F : Signal) := μ.avg F + μ.avg (star F)

lemma symMean_of_re (μ ν : Law) (F : Signal)
    (h : ∑ i, ν.p i * (F (ν.t i)).re = ∑ i, μ.p i * (F (μ.t i)).re) :
    symMean ν F = symMean μ F := by
  have he : (ν.avg F).re = (μ.avg F).re := by
    simpa [Law.avg_def, Complex.re_sum] using h
  simp only [symMean, Law.avg_star, Complex.add_conj, he]

lemma symMean_star (μ : Law) (F : Signal) : symMean μ (star F) = symMean μ F := by
  simp [symMean, add_comm]

lemma avg_pair (μ : Law) (F : Signal) {e : ℂ} (he : conj e = e) (he2 : e^2 = 1) :
    μ.avg ((F + e • star F) * star (F + e • star F)) =
      symMean μ (F * star F) + e * symMean μ (F*F) := by
  have he' : star e = e := he
  simp only [symMean, star_add, star_mul, star_smul, he', star_star, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, map_add, map_smul, smul_eq_mul, mul_comm (star F) F]
  linear_combination μ.avg (F * star F) * he2

variable {m : ℕ} {l w : Fin m → ℂ} {μ ν : Law}

lemma symMean_combine (μ : Law) (A B : Fin m → Signal) (hw : ∀ i, conj (w i) = w i) :
    symMean μ ((∑ i, w i • A i) * (∑ j, w j • B j)) =
      ∑ i, ∑ j, w j * (w i * symMean μ (A i * B j)) := by
  simp only [symMean, Law.avg_star, sum_mul_sum, smul_mul_assoc, mul_smul_comm,
    map_sum, map_smul, smul_eq_mul, map_mul, hw, mul_add, sum_add_distrib]

/-- The diagonal of the difference frequencies is constant. The remaining
real moments fit in the two triangles of one m by m matrix. -/
def feature (l : Fin m → ℂ) (t : ℕ) (ij : Fin m × Fin m) : ℝ :=
  if ij.1 ≤ ij.2 then ((phase l ij.1 * phase l ij.2) t).re
  else ((phase l ij.1 * star (phase l ij.2)) t).re

lemma same_pairs (hr : ∀ i, conj (l i) = l i)
    (he : ∀ j, ∑ i, ν.p i * feature l (ν.t i) j = ∑ i, μ.p i * feature l (μ.t i) j) :
    (∀ i j, symMean ν (phase l i * phase l j) = symMean μ (phase l i * phase l j)) ∧
    (∀ i j, symMean ν (phase l i * star (phase l j)) =
      symMean μ (phase l i * star (phase l j))) := by
  have plus (i j : Fin m) (h : i ≤ j) :
      symMean ν (phase l i * phase l j) = symMean μ (phase l i * phase l j) :=
    symMean_of_re μ ν _ (by simpa [feature, h] using he (i,j))
  have minus (i j : Fin m) (h : j < i) :
      symMean ν (phase l i * star (phase l j)) = symMean μ (phase l i * star (phase l j)) :=
    symMean_of_re μ ν _ (by simpa [feature, not_le.mpr h] using he (i,j))
  constructor
  · intro i j
    rcases le_total i j with h | h
    · exact plus i j h
    · rw [mul_comm]; exact plus j i h
  · intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · rw [← symMean_star, ← symMean_star μ, star_mul, star_star]
      exact minus j i h
    · rw [phase_mul_star l hr]
      simp [symMean]
    · exact minus i j h

lemma same_entry (hr : ∀ i, conj (l i) = l i) (hw : ∀ i, conj (w i) = w i)
    {e : ℂ} (he : conj e = e) (he2 : e^2 = 1)
    (ht : ∀ j, ∑ i, ν.p i * feature l (ν.t i) j = ∑ i, μ.p i * feature l (μ.t i) j) :
    let U := rebuild l w e
    ν.avg (U * star U) = μ.avg (U * star U) := by
  obtain ⟨plus, minus⟩ := same_pairs hr ht
  have hw' (i : Fin m) : star (w i) = w i := hw i
  simp only [rebuild, avg_pair _ _ he he2]
  simp only [combine, star_sum, star_smul, hw',
    symMean_combine _ _ _ hw, plus, minus]

lemma same_walk {ζ : ℂ} (h : IsPrimitiveRoot ζ (2*m+1))
    (ht : ∀ j, ∑ i, ν.p i * feature (eig (m := m) ζ) (ν.t i) j =
      ∑ i, μ.p i * feature (eig (m := m) ζ) (μ.t i) j)
    (a b : Fin (2*m)) :
    ∑ i, ν.p i * ‖walk (2*m) (ν.t i) a b‖^2 =
    ∑ i, μ.p i * ‖walk (2*m) (μ.t i) a b‖^2 := by
  let U := fun t => walk (2*m) t a b
  have he : ν.avg (U * star U) = μ.avg (U * star U) := by
    unfold U
    rw [walk_entry h a b]
    exact same_entry (eig_real h) (W_real (vertex_unit h a) (vertex_unit h b))
      (sign_real a b) (sign_sq a b) ht
  apply probability_of_average ν U
  rw [he]
  simp only [Law.avg_def, Pi.mul_apply, Pi.star_apply, Complex.star_def, mul_conj,
    normSq_eq_norm_sq, ofReal_sum, ofReal_mul, U]

end PathMixing
