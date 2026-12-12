module

public import PathMixing.Symmetry

/-! A radial square. The polynomial uses ordinary powers of the squared
amplitude, so the five scalar moments suffice without counting monomials. -/
@[expose] public section
noncomputable section
namespace PathMixing
open Finset Complex
open scoped ComplexConjugate

def slack (m : ℝ) := m * (20*m^3 + 180*m^2 - 154*m + 945)
def volume (m : ℝ) := 8*m * (20*m^3 + 19*m^2 - 19*m + 114)

lemma slack_pos {m : ℝ} (hm : 1 ≤ m) : 0 < slack m := by
  unfold slack
  apply mul_pos (by linarith)
  nlinarith [show 0 ≤ m^3 by positivity]

lemma volume_pos {m : ℝ} (hm : 1 ≤ m) : 0 < volume m := by
  unfold volume
  apply mul_pos (by linarith)
  nlinarith [show 0 ≤ m^3 by positivity]

def bias (m : ℝ) (X : Signal) : Signal :=
  fun t => (X t ^ 2 - 10*m*X t + 18*(m:ℂ)^2)^2 + (slack m : ℂ)

def Law.tilt (μ : Law) (g : Signal) (d : ℝ) (hd : 0 < d)
    (hg : ∀ t, 0 ≤ (g t).re) (ht : μ.avg g = (d : ℂ)) : Law where
  Ω := μ.Ω
  t := μ.t
  p i := μ.p i * (g (μ.t i)).re / d
  pos := μ.pos
  nonneg i := div_nonneg (mul_nonneg (μ.nonneg i) (hg _)) hd.le
  total := by
    rw [← sum_div, div_eq_iff hd.ne', one_mul]
    have h := congrArg Complex.re ht
    simpa [Law.avg_def, Complex.re_sum] using h

lemma Law.avg_tilt (μ : Law) (g : Signal) (d : ℝ) (hd : 0 < d)
    (hg : ∀ t, 0 ≤ (g t).re) (ht : μ.avg g = (d:ℂ))
    (hr : ∀ t, ((g t).re:ℂ) = g t) (f : Signal) :
    (μ.tilt g d hd hg ht).avg f = μ.avg (f * g) / d := by
  simp only [Law.avg_def, tilt, ofReal_div, ofReal_mul, hr, Pi.mul_apply, sum_div]
  apply sum_congr rfl
  intro i _
  ring

lemma weighted (μ : Law) (m : ℝ) (X f : Signal) :
    let a : ℂ := m
    μ.avg (f * bias m X) =
    μ.avg (f * X^4) - 20*a * μ.avg (f * X^3) +
    136*a^2 * μ.avg (f * X^2) - 360*a^3 * μ.avg (f * X^1) +
    (324*a^4 + (slack m:ℂ)) * μ.avg (f * X^0) := by
  intro a
  have hp : f * bias m X = f * X^4 - (20*a) • (f * X^3) +
      (136*a^2) • (f * X^2) - (360*a^3) • (f * X^1) +
      (324*a^4 + (slack m:ℂ)) • (f * X^0) := by
    funext t
    simp [bias, a]
    ring
  rw [hp]
  simp only [map_add, map_sub, map_smul, smul_eq_mul]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {μ : Law} {l : ι → ℂ}

omit [DecidableEq ι] in
lemma bias_real (l : ι → ℂ) (m : ℝ) (hm : 1 ≤ m) (t : ℕ) :
    let g := bias m (powerSum l univ) t
    0 ≤ g.re ∧ (g.re : ℂ) = g := by
  let a := Complex.normSq (amp l univ t)
  have he : powerSum l univ t = (a:ℂ) := Complex.mul_conj _
  let b := (a ^ 2 - 10*m*a + 18*m^2)^2 + slack m
  have he' : bias m (powerSum l univ) t = (b:ℂ) := by simp [bias, he, b]
  simp only [he', Complex.ofReal_re, and_true]
  exact add_nonneg (sq_nonneg _) (slack_pos hm).le

lemma bias_total (ex : Exact μ l) (hr : ∀ i, conj (l i) = l i) :
    μ.avg (bias (Fintype.card ι) (powerSum l univ)) = (volume (Fintype.card ι) : ℂ) := by
  have h := weighted μ (Fintype.card ι) (powerSum l univ) 1
  simp only [one_mul, avg_diag ex hr 4 (by decide), avg_diag ex hr 3 (by decide),
    avg_diag ex hr 2 (by decide), avg_diag ex hr 1 (by decide), avg_diag ex hr 0 (by decide)] at h
  rw [h]
  norm_num [slack, volume, moment]
  ring

set_option maxHeartbeats 800000 in
lemma bias_corr (ex : Exact μ l) (hr : ∀ i, conj (l i) = l i)
    {i j : ι} (h : i ≠ j) (hm : 2 ≤ Fintype.card ι) :
    let m : ℂ := Fintype.card ι
    (2*m) * μ.avg (phase l i * star (phase l j) *
      bias (Fintype.card ι) (powerSum l univ)) = -(volume (Fintype.card ι) : ℂ) := by
  intro m
  have hm2 : 2 ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hm
  have hn : m * (m-1) ≠ 0 := by
    have h0 : (Fintype.card ι : ℝ) ≠ 0 := by linarith
    have h1 : (Fintype.card ι : ℝ) ≠ 1 := by linarith
    exact mul_ne_zero (by unfold m; exact_mod_cast h0) (sub_ne_zero.mpr (by unfold m; exact_mod_cast h1))
  apply mul_left_cancel₀ hn
  rw [weighted]
  have e := fun k hk => corr_identity ex hr k hk h
  let a : ℝ := Fintype.card ι
  linear_combination (norm := (norm_num [moment, slack, volume, a, m]; ring))
    (2*m) * e 4 (by decide) - (2*m*20*m) * e 3 (by decide) +
    (2*m*136*m^2) * e 2 (by decide) - (2*m*360*m^3) * e 1 (by decide) +
    (2*m*(324*m^4+(slack a:ℂ))) * e 0 (by decide)

theorem moment_law (l : ι → ℂ) (hr : ∀ i, conj (l i) = l i)
    (hi : ∀ i, IsIntegral ℤ (l i)) (hf : ShortFree l) (hm : 2 ≤ Fintype.card ι) :
    ∃ ν : Law, (∀ i j, ν.avg (phase l i * phase l j) = 0) ∧
        ∀ i j, i ≠ j → ν.avg (phase l i * star (phase l j)) =
          -1 / (2 * (Fintype.card ι : ℂ)) := by
  obtain ⟨μ, ex⟩ := exact_exists l hr hi hf
  let a : ℝ := Fintype.card ι
  have ha : 1 ≤ a := by unfold a; exact_mod_cast (show 1 ≤ Fintype.card ι by omega)
  let g := bias a (powerSum l univ)
  have ht := bias_total ex hr
  have hp := volume_pos ha
  have hg : ∀ t, 0 ≤ (g t).re := fun t => (bias_real l a ha t).1
  have hreal : ∀ t, ((g t).re:ℂ) = g t := fun t => (bias_real l a ha t).2
  refine ⟨μ.tilt g (volume a) hp hg ht, ?_, ?_⟩
  · intro i j
    rw [Law.avg_tilt _ _ _ _ _ _ hreal]
    unfold g
    rw [weighted]
    simp only [vanish ex hr 4 (by decide), vanish ex hr 3 (by decide),
      vanish ex hr 2 (by decide), vanish ex hr 1 (by decide), vanish ex hr 0 (by decide)]
    ring
  · intro i j hij
    rw [Law.avg_tilt _ _ _ _ _ _ hreal, div_eq_div_iff]
    · rw [mul_comm, neg_one_mul]
      exact bias_corr ex hr hij hm
    · exact_mod_cast hp.ne'
    · have h2 : 0 < Fintype.card ι := by omega
      exact mul_ne_zero (by norm_num) (by exact_mod_cast h2.ne')

end PathMixing
