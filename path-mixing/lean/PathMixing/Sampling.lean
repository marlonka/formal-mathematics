module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic

/-!
Finite exact quadrature on the positive integers.  A separate three-point
factor kills each unwanted unit frequency. No closure theorem is needed.
-/
@[expose] public section
noncomputable section
namespace PathMixing
open Finset Complex
open scoped ComplexConjugate

abbrev Signal := ℕ → ℂ

/-- A finite probability space equipped with positive integer readout times.
Different outcomes may give the same time. -/
structure Law where
  Ω : Type
  [finite : Fintype Ω]
  t : Ω → ℕ
  p : Ω → ℝ
  pos : ∀ i, 0 < t i
  nonneg : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

attribute [instance] Law.finite

def Law.avg (μ : Law) : Signal →ₗ[ℂ] ℂ where
  toFun f := ∑ i, (μ.p i : ℂ) * f (μ.t i)
  map_add' f g := by simp [mul_add, sum_add_distrib]
  map_smul' c f := by simp [mul_sum, mul_left_comm]

theorem Law.avg_def (μ : Law) (f : Signal) :
    μ.avg f = ∑ i, (μ.p i : ℂ) * f (μ.t i) := rfl

@[simp] theorem Law.avg_one (μ : Law) : μ.avg 1 = 1 := by
  simp [Law.avg_def, ← Complex.ofReal_sum, μ.total]

def Law.conv (μ ν : Law) : Law where
  Ω := μ.Ω × ν.Ω
  t ij := μ.t ij.1 + ν.t ij.2
  p ij := μ.p ij.1 * ν.p ij.2
  pos ij := Nat.add_pos_left (μ.pos _) _
  nonneg _ := mul_nonneg (μ.nonneg _) (ν.nonneg _)
  total := by simp [Fintype.sum_prod_type, ← mul_sum, μ.total, ν.total]

def wave (z : ℂ) : Signal := fun t => z ^ t

theorem Law.conv_wave (μ ν : Law) (z : ℂ) :
    (μ.conv ν).avg (wave z) = μ.avg (wave z) * ν.avg (wave z) := by
  simp only [Law.avg_def, Law.conv, Fintype.sum_prod_type, wave, pow_add, ofReal_mul,
    sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

lemma unit_equation {z : ℂ} (h : ‖z‖ = 1) : z.re ^ 2 + z.im ^ 2 = 1 := by
  simpa [Complex.normSq_apply, sq, h] using Complex.normSq_eq_norm_sq z

lemma unit_neg_power (z : ℂ) (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    ∃ k : ℕ, (z ^ k).re ≤ 0 := by
  have h₀ := unit_equation hz
  have h₁ : z.re < 1 := by
    by_contra! h
    have hr : z.re = 1 := by nlinarith [sq_nonneg z.im]
    have hi : z.im = 0 := by nlinarith
    exact hne (Complex.ext hr hi)
  by_contra! h
  have bound (n : ℕ) : ∃ k : ℕ, (z ^ k).re ≤ 1 - (n+1 : ℝ) * (1-z.re) := by
    induction n with
    | zero => exact ⟨1, by simp⟩
    | succ n ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨k*2, ?_⟩
      have hh := unit_equation (z := z^k) (by simp [hz])
      rw [pow_mul, sq, Complex.mul_re, Nat.cast_succ]
      have hk' : (z^k).re ≤ z.re := by nlinarith [show (0:ℝ) ≤ n by positivity]
      nlinarith [mul_nonneg (h k).le (show 0 ≤ 1 - (z^k).re by linarith)]
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - z.re))
  obtain ⟨k, hk⟩ := bound n
  exact (not_lt.mpr hk) (by linarith [(div_lt_iff₀ (by linarith : 0 < 1-z.re)).mp hn, h k])

lemma kill_one (z : ℂ) (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    ∃ μ : Law, μ.avg (wave z) = 0 := by
  obtain ⟨k, hk⟩ := unit_neg_power z hz hne
  let a := -2 * (z^k).re
  have ha : 0 ≤ a := by unfold a; linarith
  let d := 2 + a
  have hd : 0 < d := by unfold d; positivity
  let μ : Law := {
    Ω := Fin 3
    t := fun i => k * i.val + 1
    p := fun i => (if i = 1 then a else 1) / d
    pos := fun i => Nat.succ_pos _
    nonneg := fun i => div_nonneg (by split <;> positivity) hd.le
    total := by
      simp [Fin.sum_univ_succ]
      field_simp
      unfold d
      ring }
  have hw : (z^k)^2 + (a : ℂ) * z^k + 1 = 0 := by
    have he := unit_equation (z := z^k) (by simp [hz])
    unfold a
    apply Complex.ext <;> simp [sq, Complex.mul_re, Complex.mul_im] <;> nlinarith
  refine ⟨μ, ?_⟩
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  simp [Law.avg_def, μ, Fin.sum_univ_succ, wave, pow_add, pow_mul]
  field_simp
  linear_combination z * hw

theorem exact_quadrature (s : Finset ℂ) (hu : ∀ z ∈ s, ‖z‖ = 1) :
    ∃ μ : Law, ∀ z ∈ s, z ≠ 1 → μ.avg (wave z) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨{ Ω := Unit, t := fun _ => 1, p := fun _ => 1, pos := by simp,
             nonneg := by simp, total := by simp }, by simp⟩
  | @insert z s hzs ih =>
    obtain ⟨μ, hμ⟩ := ih (fun w hw => hu w (mem_insert_of_mem hw))
    by_cases hz : z = 1
    · exact ⟨μ, by simp [hz]; exact hμ⟩
    obtain ⟨ν, hν⟩ := kill_one z (hu z (mem_insert_self ..)) hz
    refine ⟨μ.conv ν, fun w hw hn => ?_⟩
    rw [Law.conv_wave]
    rcases mem_insert.mp hw with rfl | hw
    · rw [hν, mul_zero]
    · rw [hμ w hw hn, zero_mul]

end PathMixing
