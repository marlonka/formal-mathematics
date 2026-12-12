module

public import PathMixing.Average
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Normed

@[expose] public section
noncomputable section
namespace PathMixing
open Finset Complex
open scoped Classical ComplexConjugate

abbrev Square (N : ℕ) := Matrix (Fin N) (Fin N) ℂ

/-- Adjacency matrix of the undirected unweighted path on N vertices. -/
def pathAdj (N : ℕ) : Square N :=
  Matrix.of fun a b => if a.val + 1 = b.val ∨ b.val + 1 = a.val then 1 else 0

def walk (N t : ℕ) : Square N := NormedSpace.exp (((t : ℂ)*I) • pathAdj N)

open scoped Matrix.Norms.Operator in
lemma exp_eigen {N : ℕ} {M P : Square N} {z : ℂ} (h : M * P = z • P) :
    NormedSpace.exp M * P = exp z • P := by
  have pow (n : ℕ) : M^n * P = z^n • P := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_assoc, h, Matrix.mul_smul, ih, smul_smul, mul_comm z, ← pow_succ]
  rw [Complex.exp_eq_exp_ℂ]
  apply ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) M).mul_right P).unique
  apply ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) z).smul_const P).congr_fun
  intro n
  rw [Matrix.smul_mul, pow, smul_smul, smul_eq_mul]

lemma adjacent_sum {N : ℕ} (a : Fin N) (F : ℕ → ℂ) (h0 : F 0 = 0) (hN : F (N+1) = 0) :
    ∑ j : Fin N, pathAdj N a j * F (j.val+1) = F a.val + F (a.val+2) := by
  have split (j : Fin N) : pathAdj N a j * F (j.val+1) =
      (if j.val + 1 = a.val then F (j.val+1) else 0) +
      (if a.val + 1 = j.val then F (j.val+1) else 0) := by
    rw [pathAdj, Matrix.of_apply]
    split_ifs <;> first | omega | simp
  simp only [split, sum_add_distrib]
  congr 1
  · by_cases ha : a.val = 0
    · simp [ha, h0]
    let i : Fin N := ⟨a.val-1, by omega⟩
    have hi : i.val + 1 = a.val := by simp [i]; omega
    rw [sum_eq_single_of_mem i (mem_univ i)]
    · simp [hi]
    · intro j _ hj
      exact ite_eq_right (by intro h; exact hj (Fin.ext (by omega)))
  · by_cases ha : a.val + 1 = N
    · have hnot (j : Fin N) : a.val + 1 ≠ j.val := by omega
      simp only [ite_eq_right (hnot _), sum_const_zero, show a.val+2=N+1 by omega, hN]
    let i : Fin N := ⟨a.val+1, by omega⟩
    rw [sum_eq_single_of_mem i (mem_univ i)]
    · simp [i]
    · intro j _ hj
      exact ite_eq_right (by intro h; exact hj (Fin.ext h.symm))

def mode (r e : ℂ) (n : ℕ) := e^n * (r^n - (r^n)⁻¹)

lemma recurrence {r e : ℂ} (hr : r ≠ 0) (he : e^2 = 1) (n : ℕ) :
    mode r e n + mode r e (n+2) = (e * (r+r⁻¹)) * mode r e (n+1) := by
  unfold mode
  rw [pow_add e n 2, he, pow_add r n 2, pow_succ e, pow_succ r]
  field_simp
  ring_nf
  rw [he]
  ring

variable {m : ℕ} {ζ : ℂ}

def projector (ζ e : ℂ) (i : Fin m) : Square (2*m) :=
  Matrix.of fun a b => -(mode (root ζ i) e (a.val+1) * mode (root ζ i) e (b.val+1)) /
    (2 * orderC m)

lemma root_pow (h : IsPrimitiveRoot ζ (2*m+1)) {k : ℕ} (a : Fin k) :
    root ζ a ^ (2*m+1) = 1 := by
  rw [root, ← pow_mul, Nat.mul_comm, pow_mul, h.pow_eq_one, one_pow]

lemma vertex_ne (h : IsPrimitiveRoot ζ (2*m+1)) (a : Fin (2*m)) :
    root ζ a ≠ 1 := by
  intro he
  have H := h.pow_inj (i := a.val + 1) (j := 0) (by omega) (by omega) (by simpa [root] using he)
  omega

lemma vertex_unit (h : IsPrimitiveRoot ζ (2*m+1)) (a : Fin (2*m)) :
    ‖root ζ a‖ = 1 := by
  rw [root, norm_pow, h.norm'_eq_one (by omega), one_pow]

lemma path_eigen (h : IsPrimitiveRoot ζ (2*m+1)) {e : ℂ} (he : e^2 = 1) (i : Fin m) :
    pathAdj (2*m) * projector ζ e i = (e * eig ζ i) • projector ζ e i := by
  ext a b : 1
  let r := root ζ i
  let F (n : ℕ) := -(mode r e n * mode r e (b.val+1)) / (2 * orderC m)
  have f0 : F 0 = 0 := by simp [F, mode]
  have fn : F (2*m+1) = 0 := by simp [F, mode, r, root_pow h]
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  change ∑ j : Fin (2*m), pathAdj (2*m) a j * F (j.val+1) = (e * (r+r⁻¹)) * F (a.val+1)
  rw [adjacent_sum a F f0 fn]
  have hr : r ≠ 0 := root_ne (by omega) (root_pow h i)
  unfold F
  rw [← mul_div_assoc, mul_neg, ← mul_assoc, ← recurrence hr he]
  ring

lemma projector_entry (ζ e : ℂ) (i : Fin m) (a b : Fin (2*m)) :
    projector ζ e i a b =
    e^(a.val+1+(b.val+1)) * W (root ζ a) (root ζ b) i := by
  have commute (v : Fin (2*m)) : root (root ζ v) i = root ζ i ^ (v.val+1) := by
    simp only [root, ← pow_mul, Nat.mul_comm]
  simp only [projector, Matrix.of_apply, mode, W, diff, commute, pow_add e]
  ring

def paritySign {N : ℕ} (a b : Fin N) := (-1 : ℂ)^(a.val+1+(b.val+1))

lemma sign_sq {N : ℕ} (a b : Fin N) : paritySign a b ^ 2 = 1 := by
  rw [paritySign, ← pow_mul, Nat.mul_comm, pow_mul]
  simp

lemma sign_real {N : ℕ} (a b : Fin N) : conj (paritySign a b) = paritySign a b := by
  simp [paritySign]

lemma full_basis (h : IsPrimitiveRoot ζ (2*m+1)) :
    ∑ i : Fin m, (projector ζ 1 i + projector ζ (-1) i) = 1 := by
  ext a b : 1
  have hd : root ζ a / root ζ b = 1 ↔ a = b := by
    rw [div_eq_one_iff_eq (root_ne (by omega) (root_pow h b))]
    refine ⟨fun H => Fin.ext (Nat.succ.inj (h.pow_inj (i := a.val+1) (j := b.val+1)
      (by omega) (by omega) H)), by rintro rfl; rfl⟩
  have hp (H : root ζ a * root ζ b = 1) : paritySign a b = -1 := by
    rw [root, root, ← pow_add, h.pow_eq_one_iff_dvd] at H
    rw [paritySign, Nat.eq_of_dvd_of_lt_two_mul (by omega) H (by omega), pow_succ, pow_mul]
    simp
  rw [Matrix.sum_apply, Matrix.one_apply]
  simp only [Matrix.add_apply, projector_entry, one_pow, one_mul, sum_add_distrib, ← mul_sum,
    sum_W (root_pow h a) (root_pow h b)]
  change _ + paritySign a b * _ = _
  by_cases hab : a = b
  · have hh := mark_disjoint (root_pow h a) (root_pow h b) (vertex_ne h a) (hd.mpr hab)
    have hsign : paritySign a b = 1 := by
      subst b
      rw [paritySign, ← two_mul, pow_mul]
      simp
    rw [hsign]
    simp only [mark, ite_eq_left (hd.mpr hab), ite_eq_right hh, ite_eq_left hab]
    norm_num
  · rw [ite_eq_right hab]
    by_cases hprod : root ζ a * root ζ b = 1
    · rw [hp hprod]
      ring
    · simp [mark, hd, hab, hprod]

lemma evolution (h : IsPrimitiveRoot ζ (2*m+1)) (e : ℂ) (he : e^2 = 1) (i : Fin m) (t : ℕ) :
    walk (2*m) t * projector ζ e i =
      exp (t * I * (e * eig ζ i)) • projector ζ e i := by
  apply exp_eigen
  rw [Matrix.smul_mul, path_eigen h he, smul_smul]

end PathMixing
