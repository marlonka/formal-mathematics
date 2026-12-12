module

public import PathMixing.Spectrum

@[expose] public section
noncomputable section
namespace PathMixing
open Finset Complex
open scoped Classical ComplexConjugate

variable {m : ℕ} {x y : ℂ}

def orderC (m : ℕ) : ℂ := 2 * (m:ℂ) + 1

lemma orderC_ne (m : ℕ) : orderC m ≠ 0 := by
  have hn : (↑(2*m+1) : ℂ) ≠ 0 := by exact_mod_cast (show 2*m+1 ≠ 0 by omega)
  simpa [orderC] using hn

def mark (x : ℂ) : ℂ := if x = 1 then 1 else 0

def diff (x : ℂ) (i : Fin m) := root x i - (root x i)⁻¹

def W (x y : ℂ) (i : Fin m) := -(diff x i * diff y i) / (2 * orderC m)

lemma root_ne {k : ℕ} (hk : 0 < k) (hx : x^k = 1) : x ≠ 0 := by
  rintro rfl
  simp [zero_pow hk.ne'] at hx

lemma mark_sq (hx : x^(2*m+1) = 1) : mark (x^2) = mark x := by
  have h : x^2 = 1 ↔ x = 1 := by
    constructor
    · intro h
      rw [pow_succ, pow_mul, h, one_pow, one_mul] at hx
      exact hx
    · simp +contextual
  simp [mark, h]

lemma sum_eig (hx : x^(2*m+1) = 1) :
    ∑ i : Fin m, eig x i = orderC m * mark x - 1 := by
  by_cases h : x = 1
  · subst x
    simp [orderC, mark, eig, root]
    ring
  have eq : (univ : Finset (Fin m × Bool)).image exponent = Ico 1 (2*m+1) := by
    apply eq_of_subset_of_card_le
    · intro n hn
      obtain ⟨a, _, rfl⟩ := mem_image.mp hn
      rw [mem_Ico]
      unfold exponent
      split <;> omega
    · rw [card_image_of_injective _ exponent_inj, Nat.card_Ico]
      simp
      omega
  have H := sum_Ico_eq_sub (fun n => x^n) (show 1 ≤ 2*m+1 by omega)
  rw [← eq, sum_image exponent_inj.injOn, Fintype.sum_prod_type, geom_sum_eq h, hx] at H
  have he (i : Fin m) : (root x i)⁻¹ = x^(2*m-i.val) := by
    apply inv_eq_of_mul_eq_one_right
    rw [root, ← pow_add, show i.val+1+(2*m-i.val) = 2*m+1 by omega, hx]
  simp only [eig, he]
  simpa [mark, h, Fintype.sum_bool, exponent, root] using H

lemma product_diff (hx : x ≠ 0) (hy : y ≠ 0) (i : Fin m) :
    diff x i * diff y i = eig (x*y) i - eig (x/y) i := by
  simp only [diff, eig, root, mul_pow, div_pow]
  field_simp
  ring

lemma square_diff (hx : x ≠ 0) (hy : y ≠ 0) (i : Fin m) :
    (diff x i * diff y i)^2 = eig ((x*y)^2) i + eig ((x/y)^2) i -
      2 * eig (x^2) i - 2 * eig (y^2) i + 4 := by
  simp only [diff, eig, root, mul_pow, div_pow]
  field_simp
  ring

lemma sum_W (hx : x^(2*m+1) = 1) (hy : y^(2*m+1) = 1) :
    ∑ i : Fin m, W x y i = (mark (x/y) - mark (x*y))/2 := by
  have hp : (x*y)^(2*m+1) = 1 := by rw [mul_pow, hx, hy, mul_one]
  have hd : (x/y)^(2*m+1) = 1 := by rw [div_pow, hx, hy, div_one]
  have hn := orderC_ne m
  simp only [W, product_diff (root_ne (by omega) hx) (root_ne (by omega) hy),
    ← sum_div, sum_neg_distrib, sum_sub_distrib, sum_eig hp, sum_eig hd]
  field_simp
  ring

lemma sum_W_sq (hx : x^(2*m+1) = 1) (hy : y^(2*m+1) = 1) (hx1 : x ≠ 1) (hy1 : y ≠ 1) :
    ∑ i : Fin m, W x y i ^ 2 = (2 + mark (x/y) + mark (x*y)) / (4 * orderC m) := by
  have hp : (x*y)^(2*m+1) = 1 := by rw [mul_pow, hx, hy, mul_one]
  have hd : (x/y)^(2*m+1) = 1 := by rw [div_pow, hx, hy, div_one]
  have sq {z : ℂ} (hz : z^(2*m+1) = 1) : (z^2)^(2*m+1) = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hz, one_pow]
  have hn := orderC_ne m
  simp only [W, div_pow, neg_sq]
  simp only [square_diff (root_ne (by omega) hx) (root_ne (by omega) hy),
    ← sum_div, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, sum_eig (sq hp), sum_eig (sq hd), sum_eig (sq hx),
    sum_eig (sq hy), mark_sq hp, mark_sq hd, mark_sq hx, mark_sq hy,
    show mark x = 0 by simp [mark, hx1], show mark y = 0 by simp [mark, hy1]]
  field_simp
  unfold orderC
  ring

lemma W_real (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (i : Fin m) : conj (W x y i) = W x y i := by
  have co {z : ℂ} (hz : ‖z‖ = 1) : conj (diff z i) = -diff z i := by
    have hu : ‖root z i‖ = 1 := by rw [root, norm_pow, hz, one_pow]
    simp [diff, conj_of_unit hu]
  simp [W, co hx, co hy, orderC, map_ofNat]

end PathMixing
