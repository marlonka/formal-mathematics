module

public import PathMixing.Sampling

@[expose] public section
noncomputable section
namespace PathMixing
open Finset Complex
open scoped Classical ComplexConjugate

/-! A finite-dimensional support reduction by eliminating linear dependence. -/

variable {α β : Type} [Fintype α]

lemma drop_weight (v : α → β → ℝ) (p : α → ℝ) (hp : ∀ i, 0 ≤ p i)
    (h : ¬ (LinearIndependent ℝ v ∧ ∀ i, 0 < p i)) :
    ∃ w : α → ℝ, (∀ i, 0 ≤ w i) ∧ (∃ i, w i = 0) ∧
      ∑ i, w i • v i = ∑ i, p i • v i := by
  by_cases hpos : ∀ i, 0 < p i
  · obtain ⟨g, hg, a, ha⟩ := Fintype.not_linearIndependent_iff.mp
      (fun hi => h ⟨hi, hpos⟩)
    obtain ⟨c, hc, hca⟩ : ∃ c : α → ℝ, ∑ i, c i • v i = 0 ∧ 0 < c a := by
      rcases lt_or_gt_of_ne ha with hlt | hgt
      · exact ⟨-g, by simp [sum_neg_distrib, hg], by simpa using hlt⟩
      · exact ⟨g, hg, hgt⟩
    obtain ⟨b, hb, hmin⟩ := exists_min_image (univ.filter (fun i => 0 < c i))
      (fun i => p i / c i) ⟨a, by simp [hca]⟩
    have hcb := (mem_filter.mp hb).2
    let r := p b / c b
    have hr : 0 ≤ r := div_nonneg (hp b) hcb.le
    refine ⟨fun i => p i - r * c i, ?_, ⟨b, by simp [r, hcb.ne']⟩, ?_⟩
    · intro i
      apply sub_nonneg.mpr
      by_cases hi : 0 < c i
      · exact (le_div_iff₀ hi).mp (hmin i (by simp [hi]))
      · exact (mul_nonpos_of_nonneg_of_nonpos hr (le_of_not_gt hi)).trans (hp i)
    · simp only [sub_smul, mul_smul, sum_sub_distrib, ← smul_sum, hc, smul_zero, sub_zero]
  · push Not at hpos
    obtain ⟨a, ha⟩ := hpos
    exact ⟨p, hp, ⟨a, le_antisymm ha (hp a)⟩, rfl⟩

def liftFeature (f : ℕ → β → ℝ) (t : ℕ) : Option β → ℝ
  | none => 1
  | some i => f t i

theorem compress [Fintype β] (f : ℕ → β → ℝ) (μ : Law) :
    ∃ ν : Law, Fintype.card ν.Ω ≤ Fintype.card β + 1 ∧ Function.Injective ν.t ∧
      (∀ i, 0 < ν.p i) ∧ ∀ j, ∑ i, ν.p i * f (ν.t i) j = ∑ i, μ.p i * f (μ.t i) j := by
  let v := liftFeature f ∘ μ.t
  by_cases hi : LinearIndependent ℝ v ∧ ∀ i, 0 < μ.p i
  · exact ⟨μ, by simpa [Module.finrank_pi] using hi.1.fintype_card_le_finrank,
      fun _ _ h => hi.1.injective (congrArg (liftFeature f) h), hi.2, fun _ => rfl⟩
  obtain ⟨w, hw, ⟨a, ha⟩, he⟩ := drop_weight v μ.p μ.nonneg hi
  let P (i : μ.Ω) := 0 < w i
  have eq (j : Option β) :
      ∑ i : Subtype P, w i * v i j = ∑ i, μ.p i * v i j := by
    have hc := congrFun he j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hc
    rw [← hc, ← sum_subtype (univ.filter P) (fun i => by simp [P]) (fun i => w i * v i j)]
    exact sum_subset (subset_univ _) (by
      intro i _ h
      have hh : w i ≤ 0 := by simpa [P] using h
      rw [le_antisymm hh (hw i), zero_mul])
  let ν : Law := {
    Ω := Subtype P
    t := fun i => μ.t i
    p := fun i => w i
    pos := fun i => μ.pos i
    nonneg := fun i => hw i
    total := by simpa [v, liftFeature, μ.total] using eq none }
  have lt : Fintype.card ν.Ω < Fintype.card μ.Ω :=
    Fintype.card_subtype_lt (p := P) (x := a) (by simp [P, ha])
  obtain ⟨ρ, hsize, hinj, hpos, hm⟩ := compress f ν
  exact ⟨ρ, hsize, hinj, hpos, fun j => (hm j).trans (eq (some j))⟩
termination_by Fintype.card μ.Ω

end PathMixing
