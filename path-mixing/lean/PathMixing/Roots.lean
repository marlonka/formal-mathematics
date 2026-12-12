module

public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.Tactic

/-! Small supports of rational relations among roots of unity.
We count distinct roots, regardless of the size of their coefficients. -/
@[expose] public section
noncomputable section
namespace PathMixing
open Finset Complex Polynomial
open scoped Classical

def coeffSum (s : Finset ℂ) (c : ℂ → ℤ) (k : ℕ) :=
  ∑ z ∈ s, (c z : ℂ) * z ^ k

lemma transfer {n k : ℕ} (hn : 0 < n) (hk : k.Coprime n) {s : Finset ℂ}
    {c : ℂ → ℤ} (hs : ∀ z ∈ s, z^n = 1) (he : coeffSum s c 1 = 0) :
    coeffSum s c k = 0 := by
  let ζ := exp (2 * Real.pi * I / n)
  have hz : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
  let : NeZero n := ⟨hn.ne'⟩
  choose! a _ ha using fun z h => hz.eq_pow_of_pow_eq_one (hs z h)
  let P : ℚ[X] := ∑ z ∈ s, C (c z : ℚ) * X ^ (a z)
  have val (r : ℕ) : aeval (ζ ^ r) P = coeffSum s c r := by
    simp only [P, coeffSum, map_sum, map_mul, map_pow, aeval_C, aeval_X]
    apply sum_congr rfl
    intro z h
    rw [← pow_mul, Nat.mul_comm, pow_mul, ha z h]
    simp
  have hd := minpoly.dvd ℚ ζ (p := P) (by simpa using (val 1).trans he)
  have hir := cyclotomic.irreducible_rat hn
  rw [← hz.minpoly_eq_cyclotomic_of_irreducible hir,
      (hz.pow_of_coprime k hk).minpoly_eq_cyclotomic_of_irreducible hir] at hd
  obtain ⟨Q, hQ⟩ := hd
  rw [← val, hQ, map_mul, minpoly.aeval, zero_mul]

def fiber (s : Finset ℂ) (d : ℕ) (y : ℂ) := s.filter (fun z => z^d = y)

lemma orthogonal {p d : ℕ} (hp : 0 < p) {s : Finset ℂ} {c : ℂ → ℤ}
    (hs : ∀ z ∈ s, z^(d*p) = 1) {y : ℂ} (hy : y^p = 1) :
    ∑ b ∈ range p, coeffSum s c (1+d*b) * (y⁻¹)^b =
      (p:ℂ) * coeffSum (fiber s d y) c 1 := by
  have hy0 : y ≠ 0 := by rintro rfl; simp [zero_pow hp.ne'] at hy
  simp only [coeffSum, fiber, sum_filter, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro z hz
  have ht : (z^d * y⁻¹)^p = 1 := by
    rw [mul_pow, inv_pow, ← pow_mul, hs z hz, hy, inv_one, mul_one]
  simp only [pow_add, pow_mul, pow_one, mul_assoc, ← mul_pow, ← mul_sum]
  by_cases e : z^d = y
  · simp [e, hy0]
    ring
  · rw [geom_sum_eq (mt (mul_inv_eq_one₀ hy0).mp e), ht]
    simp [e]

lemma exceptional {p d : ℕ} (hp : p.Prime) {s : Finset ℂ} {c : ℂ → ℤ}
    (hd : 0 < d) (hs : ∀ z ∈ s, z^(d*p) = 1) (he : coeffSum s c 1 = 0)
    {b : ℕ} (hb : b < p) (h : coeffSum s c (1+d*b) ≠ 0) :
    p.Coprime d ∧ p ∣ 1+d*b ∧
    ∀ y : ℂ, y^p = 1 → coeffSum (fiber s d y) c 1 * y^b =
      coeffSum s c (1+d*b) / p := by
  have bad (a : ℕ) (ha : coeffSum s c (1+d*a) ≠ 0) : p ∣ 1+d*a := by
    by_contra hn
    have hc : (1+d*a).Coprime d := (Nat.coprime_add_mul_left_left ..).mpr (Nat.coprime_one_left _)
    exact ha (transfer (Nat.mul_pos hd hp.pos)
      (hc.mul_right (hp.coprime_iff_not_dvd.mpr hn).symm) hs he)
  have hc : p.Coprime d := Nat.Coprime.of_dvd_left (bad b h)
    ((Nat.coprime_add_mul_left_left ..).mpr (Nat.coprime_one_left _))
  refine ⟨hc, bad b h, ?_⟩
  intro y hy
  have hy0 : y ≠ 0 := by rintro rfl; simp [zero_pow hp.ne_zero] at hy
  have hf := orthogonal (c := c) hp.pos hs hy
  rw [sum_eq_single_of_mem b (mem_range.mpr hb)] at hf
  · have hp0 : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero b hy0)] at hf
    rw [eq_div_iff hp0, hf]
    ring
  · intro a ha hab
    by_cases hz : coeffSum s c (1+d*a) = 0
    · rw [hz, zero_mul]
    have hm := (Nat.modEq_zero_iff_dvd.mpr (bad a hz)).trans
      (Nat.modEq_zero_iff_dvd.mpr (bad b h)).symm
    exact (hab ((Nat.ModEq.cancel_left_of_coprime hc
      (Nat.ModEq.add_left_cancel (Nat.ModEq.refl 1) hm)).eq_of_lt_of_lt (mem_range.mp ha) hb)).elim

/-- All short nonempty relations have a prime number of distinct terms,
and that prime divides the order of the group. -/
def Sparse (d : ℕ) : Prop :=
  ∀ (s : Finset ℂ) (c : ℂ → ℤ), (∀ z ∈ s, z^d = 1) → (∀ z ∈ s, c z ≠ 0) →
    coeffSum s c 1 = 0 → s.Nonempty → s.card ≤ 20 → s.card.Prime ∧ s.card ∣ d

def Rough (n : ℕ) : Prop := ∀ p : ℕ, Nat.Prime p → p ∣ n → 11 ≤ p

lemma rescale (s : Finset ℂ) (c : ℂ → ℤ) {w : ℂ} (hw : w ≠ 0) :
    coeffSum (s.image (· * w)) (fun u => c (u / w)) 1 = coeffSum s c 1 * w := by
  unfold coeffSum
  rw [sum_image (fun _ _ _ _ h => mul_right_cancel₀ hw h), sum_mul]
  simp [hw, mul_assoc]

lemma zero_fiber {p d : ℕ} {s : Finset ℂ} {c : ℂ → ℤ}
    (hp : 0 < p) (hd : 0 < d) (ih : Sparse d)
    (hs : ∀ z ∈ s, z^(d*p) = 1) (hn : ∀ z ∈ s, c z ≠ 0) (hc : s.card ≤ 20)
    {x : ℂ} (hx : x ∈ s) (he : coeffSum (fiber s d (x^d)) c 1 = 0) :
    (fiber s d (x^d)).card.Prime ∧ (fiber s d (x^d)).card ∣ d := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simpa [zero_pow (Nat.mul_pos hd hp).ne'] using hs 0 hx
  let t := fiber s d (x^d)
  have ht : x ∈ t := mem_filter.mpr ⟨hx, rfl⟩
  have hw := inv_ne_zero hx0
  have hinj : Set.InjOn (· * x⁻¹) (↑t : Set ℂ) := fun _ _ _ _ h => mul_right_cancel₀ hw h
  have hcard := card_image_of_injOn hinj
  have he' := rescale t c hw
  rw [show coeffSum t c 1 = 0 from he, zero_mul] at he'
  have H := ih _ _ ?_ ?_ he' ⟨_, mem_image_of_mem _ ht⟩
    (by rw [hcard]; exact (card_le_card (filter_subset _ s)).trans hc)
  · rwa [hcard] at H
  · intro u hu
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hu
    rw [mul_pow, inv_pow, (mem_filter.mp hz).2, mul_inv_cancel₀ (pow_ne_zero _ hx0)]
  · intro u hu
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hu
    simpa [mul_assoc, hx0] using hn z (mem_filter.mp hz).1

end PathMixing
