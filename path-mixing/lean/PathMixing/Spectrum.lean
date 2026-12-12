module

public import PathMixing.Sparse
public import PathMixing.Density

@[expose] public section
noncomputable section
namespace PathMixing
open Finset Complex
open scoped Classical ComplexConjugate

lemma no_even {α : Type} {q : ℕ} (hq : 0 < q) (hr : Rough q)
    (s : Finset α) (x : α → ℂ) (c : α → ℤ) (hi : Function.Injective x)
    (hs : ∀ i ∈ s, x i ^ q = 1) (hn : ∀ i ∈ s, c i ≠ 0)
    (he : ∑ i ∈ s, (c i : ℂ) * x i = 0)
    (hc : s.card ≤ 20) (hev : s.card % 2 = 0) : s = ∅ := by
  by_contra h
  obtain ⟨i, hi'⟩ := ne_empty_iff_nonempty.mp h
  let : Nonempty α := ⟨i⟩
  let g (z : ℂ) := c (Function.invFun x z)
  have hg (j : α) : g (x j) = c j := congrArg c (Function.leftInverse_invFun hi j)
  have ha := card_image_of_injective s hi
  have H := sparse_roots q hq hr (s.image x) g
    (by intro z hz; obtain ⟨j, hj, rfl⟩ := mem_image.mp hz; exact hs j hj)
    (by intro z hz; obtain ⟨j, hj, rfl⟩ := mem_image.mp hz; rw [hg]; exact hn j hj)
    (by rw [coeffSum, sum_image hi.injOn]; simpa [hg] using he)
    ⟨_, mem_image_of_mem _ hi'⟩ (ha.trans_le hc)
  rw [ha] at H
  have := hr _ H.1 H.2
  have := H.1.eq_two_or_odd
  omega

variable {m : ℕ} {ζ : ℂ}

def root (ζ : ℂ) (i : Fin m) := ζ ^ (i.val + 1)

def eig (ζ : ℂ) (i : Fin m) := root ζ i + (root ζ i)⁻¹

def exponent (a : Fin m × Bool) :=
  if a.2 then a.1.val + 1 else 2*m - a.1.val

lemma exponent_inj : Function.Injective (exponent (m := m)) := by
  rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩ h <;> simp [exponent, Fin.ext_iff] at * <;> omega

lemma inverse_root (h : IsPrimitiveRoot ζ (2*m+1)) (i : Fin m) :
    (root ζ i)⁻¹ = ζ^(2*m-i.val) := by
  apply inv_eq_of_mul_eq_one_right
  rw [root, ← pow_add, show i.val + 1 + (2*m-i.val) = 2*m+1 by omega, h.pow_eq_one]

lemma root_unit (h : IsPrimitiveRoot ζ (2*m+1)) (i : Fin m) : ‖root ζ i‖ = 1 := by
  rw [root, norm_pow, h.norm'_eq_one (by omega), one_pow]

lemma conj_of_unit {z : ℂ} (h : ‖z‖ = 1) : conj z = z⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [mul_conj, normSq_eq_norm_sq, h]
  norm_num

lemma eig_real (h : IsPrimitiveRoot ζ (2*m+1)) (i : Fin m) : conj (eig ζ i) = eig ζ i := by
  simp [eig, conj_of_unit (root_unit h i), add_comm]

lemma eig_integral (h : IsPrimitiveRoot ζ (2*m+1)) (i : Fin m) : IsIntegral ℤ (eig ζ i) := by
  have hz := h.isIntegral (by omega)
  rw [eig, inverse_root h, root]
  exact (hz.pow _).add (hz.pow _)

theorem eig_free (h : IsPrimitiveRoot ζ (2*m+1)) (hr : Rough (2*m+1)) :
    ShortFree (eig (m := m) ζ) := by
  intro v hw he
  let s := univ.filter (fun i => v i ≠ 0)
  have hs : s.card ≤ 10 := by
    refine le_trans ?_ hw
    rw [card_eq_sum_ones, wt]
    exact (sum_le_sum (g := fun i => (v i).natAbs)
      (fun i hi => Int.natAbs_pos.mpr (mem_filter.mp hi).2)).trans
      (sum_le_sum_of_subset (subset_univ _))
  let x (a : Fin m × Bool) := ζ ^ exponent a
  have hi : Function.Injective x := by
    have hl (a : Fin m × Bool) : exponent a < 2*m+1 := by unfold exponent; split <;> omega
    exact fun a b hab => exponent_inj (h.pow_inj (hl a) (hl b) hab)
  have hr' (a : Fin m × Bool) : (x a)^(2*m+1) = 1 := by
    unfold x
    rw [← pow_mul, Nat.mul_comm, pow_mul, h.pow_eq_one, one_pow]
  have hsum : ∑ a ∈ s ×ˢ (univ : Finset Bool), (v a.1 : ℂ) * x a = 0 := by
    rw [sum_product]
    simp only [Fintype.sum_bool, x, exponent, ite_true, Bool.false_eq_true, ite_false,
      ← mul_add, ← inverse_root h]
    unfold freq at he
    refine Eq.trans ?_ he
    exact sum_subset (subset_univ s) (by
      intro i _ hni
      have hv : v i = 0 := by simpa [s] using hni
      simp [hv])
  have empty := no_even (by omega) hr (s ×ˢ (univ : Finset Bool)) x (fun a => v a.1) hi
    (fun a _ => hr' a) (fun _ ha => (mem_filter.mp (mem_product.mp ha).1).2) hsum
    (by simp; omega) (by simp)
  funext i
  by_contra hv
  have hh : (i, true) ∈ s ×ˢ (univ : Finset Bool) :=
    mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hv⟩, mem_univ _⟩
  rw [empty] at hh
  exact notMem_empty _ hh

end PathMixing
