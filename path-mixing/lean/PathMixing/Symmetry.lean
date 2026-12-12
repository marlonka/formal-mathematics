module

public import PathMixing.Moments

@[expose] public section
noncomputable section
namespace PathMixing
open Finset Complex
open scoped ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι] {μ : Law} {l : ι → ℂ}

omit [Fintype ι] [DecidableEq ι] in
lemma phase_mul_star (l : ι → ℂ) (hr : ∀ i, conj (l i) = l i) (i : ι) :
    phase l i * star (phase l i) = 1 := by
  funext t
  simp [phase, wave, ← exp_conj, hr, ← mul_pow, ← exp_add]

lemma vanish (ex : Exact μ l) (hr : ∀ i, conj (l i) = l i) (k : ℕ) (hk : k ≤ 4)
    (i j : ι) : μ.avg (phase l i * phase l j * powerSum l univ ^ k) = 0 := by
  have hw : wt (delta i 1 + delta j 1) + k + k ≤ 10 := by
    have := wt_add (delta i 1) (delta j 1)
    simp only [wt_delta] at this
    omega
  have hh := mixed_zero (s := univ) (a := k) (b := k) ex hr _ hw (by
    intro v hv h
    have ht := congrArg (fun u : ι → ℤ => ∑ i, u i) h
    simp [sum_add_distrib, hv.2.1] at ht)
  simpa only [char_add, ← Int.natCast_one, char_delta, pow_one, mixed_same] using hh

omit [Fintype ι] in
lemma perm_pairs (a b i j : ι) (h : a ≠ b) (h' : i ≠ j) :
    ∃ e : Equiv.Perm ι, e a = i ∧ e b = j := by
  let e := Equiv.swap a i
  have he : e a = i := Equiv.swap_apply_left a i
  have hn : i ≠ e b := by rw [← he]; exact e.injective.ne h
  refine ⟨Equiv.swap (e b) j * e, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, he, Equiv.swap_apply_of_ne_of_ne hn h']
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

lemma corr_eq (ex : Exact μ l) (hr : ∀ i, conj (l i) = l i) (k : ℕ) (hk : k ≤ 4)
    {a b i j : ι} (h : a ≠ b) (h' : i ≠ j) :
    μ.avg (phase l a * star (phase l b) * powerSum l univ ^ k) =
    μ.avg (phase l i * star (phase l j) * powerSum l univ ^ k) := by
  obtain ⟨e, he, he'⟩ := perm_pairs a b i j h h'
  have hw : wt (delta a 1 + delta b (-1)) + k + k ≤ 10 := by
    have := wt_add (delta a 1) (delta b (-1))
    simp only [wt_delta] at this
    omega
  have hh := ex.mixed_perm hr e _ k hw
  have aux (r : ι → ℂ) (hr' : ∀ i, conj (r i) = r i) :
      charWave r (delta a 1 + delta b (-1)) = phase r a * star (phase r b) := by
    simpa only [Nat.cast_one, pow_one] using
      (char_add r (delta a ((1:ℕ):ℤ)) (delta b (-((1:ℕ):ℤ)))).trans
        (congrArg₂ (· * ·) (char_delta r a 1) (char_delta_neg r hr' b 1))
  rw [aux l hr, aux (l ∘ e) (fun _ => hr _), mixed_same] at hh
  simpa only [phase, Function.comp_apply, he, he'] using hh

lemma avg_diag (ex : Exact μ l) (hr : ∀ i, conj (l i) = l i)
    (k : ℕ) (hk : k ≤ 5) :
    μ.avg (powerSum l univ ^ k) = moment (Fintype.card ι) k := by
  simpa using moments ex hr univ k hk

theorem corr_identity (ex : Exact μ l) (hr : ∀ i, conj (l i) = l i)
    (k : ℕ) (hk : k ≤ 4) {i j : ι} (h : i ≠ j) :
    let m : ℂ := Fintype.card ι
    m * (m-1) * μ.avg (phase l i * star (phase l j) * powerSum l univ ^ k) =
    moment m (k+1) - m * moment m k := by
  intro m
  let y := μ.avg (phase l i * star (phase l j) * powerSum l univ ^ k)
  let d := moment m k
  have aux (a b : ι) :
      μ.avg (phase l a * star (phase l b) * powerSum l univ ^ k) =
      (if b = a then d-y else 0) + y := by
    by_cases hab : a = b
    · subst b
      rw [phase_mul_star l hr, one_mul, avg_diag ex hr k (by omega), ite_eq_left rfl]
      exact (sub_add_cancel d y).symm
    rw [ite_eq_right (Ne.symm hab), zero_add]
    exact corr_eq ex hr k hk hab h
  have e : powerSum l univ = ∑ a, ∑ b, phase l a * star (phase l b) := by
    rw [powerSum, amp, star_sum, sum_mul_sum]
  -- Expand only the first copy of the power sum.
  have z' : moment m (k+1) = ∑ a, ∑ b, μ.avg
      (phase l a * star (phase l b) * powerSum l univ ^ k) := by
    rw [← avg_diag ex hr (k+1) (by omega), pow_succ']
    nth_rw 1 [e]
    simp only [sum_mul, map_sum]
  simp only [aux, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_const,
    card_univ, nsmul_eq_mul] at z'
  change m * (m - 1) * y = moment m (k+1) - m * d
  change moment m (k+1) = m * (d-y) + m * (m*y) at z'
  rw [z']
  ring

end PathMixing
