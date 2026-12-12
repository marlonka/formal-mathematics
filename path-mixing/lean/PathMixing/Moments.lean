module

public import PathMixing.Expand
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum

/-! Moments through order five by conditioning on the last coordinate. -/
@[expose] public section
noncomputable section
namespace PathMixing
open Finset Complex
open scoped ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {μ : Law} {l : ι → ℂ}

def powerSum (l : ι → ℂ) (s : Finset ι) := amp l s * star (amp l s)

omit [Fintype ι] [DecidableEq ι] in
lemma mixed_same (l : ι → ℂ) (s : Finset ι) (k : ℕ) :
    mixed l s k k = powerSum l s ^ k := by rw [mixed, powerSum, mul_pow]

lemma Law.scale (μ : Law) (a : ℕ) (f : Signal) :
    μ.avg ((a:Signal) * f) = a * μ.avg f := by
  simp [Law.avg_def, Pi.natCast_apply, mul_sum, mul_left_comm]

theorem next_moment (ex : Exact μ l) (hr : ∀ i, conj (l i) = l i)
    (s : Finset ι) (i : ι) (hi : i ∉ s) (k : ℕ) (hk : k ≤ 5) :
    μ.avg (powerSum l (insert i s) ^ k) =
    ∑ a ∈ range (k+1), (k.choose a : ℂ)^2 * μ.avg (powerSum l s ^ (k-a)) := by
  have ha : amp l (insert i s) = phase l i + amp l s := sum_insert hi
  rw [powerSum, ha, star_add, mul_pow, add_pow, add_pow, sum_mul_sum, map_sum]
  apply sum_congr rfl
  intro a ha'
  have ha0 : a ≤ k := by simpa using ha'
  rw [map_sum, sum_eq_single_of_mem a ha']
  · have key : phase l i ^ a * star (phase l i) ^ a = 1 := by
      rw [← char_delta l i a, ← char_delta_neg l hr i a, ← char_add]
      have h : delta i (a : ℤ) + delta i (-(a:ℤ)) = 0 := by
        funext j
        by_cases e : j = i <;> simp [e]
      rw [h, char_zero]
    rw [show (phase l i ^ a * amp l s ^ (k-a) * (k.choose a:Signal)) *
        (star (phase l i) ^ a * star (amp l s) ^ (k-a) * (k.choose a:Signal)) =
        (k.choose a:Signal) * ((k.choose a:Signal) *
        ((phase l i ^ a * star (phase l i) ^ a) * powerSum l s ^ (k-a))) by
          unfold powerSum; rw [mul_pow]; ring]
    rw [key, one_mul, Law.scale, Law.scale, sq, mul_assoc]
  · intro b hb hne
    have hb0 : b ≤ k := by simpa using hb
    let u := delta i (a:ℤ) + delta i (-(b:ℤ))
    have hu : wt u ≤ a+b := by
      unfold u
      exact (wt_add _ _).trans (by simp)
    have hzero : μ.avg (charWave l u * mixed l s (k-a) (k-b)) = 0 := by
      apply mixed_zero ex hr _ (by omega)
      intro v hv h
      have hh := congrFun h i
      simp [u, hv.2.2 i hi] at hh
      omega
    unfold u at hzero
    rw [char_add, char_delta, char_delta_neg l hr] at hzero
    rw [show (phase l i ^ a * amp l s ^ (k-a) * (k.choose a:Signal)) *
        (star (phase l i) ^ b * star (amp l s) ^ (k-b) * (k.choose b:Signal)) =
        (k.choose a:Signal) * ((k.choose b:Signal) *
        ((phase l i ^ a * star (phase l i) ^ b) * mixed l s (k-a) (k-b))) by
          unfold mixed; ring]
    rw [Law.scale, Law.scale, hzero, mul_zero, mul_zero]

def moment (m : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => m
  | 2 => 2*m^2 - m
  | 3 => 6*m^3 - 9*m^2 + 4*m
  | 4 => 24*m^4 - 72*m^3 + 82*m^2 - 33*m
  | _ => 120*m^5 - 600*m^4 + 1250*m^3 - 1225*m^2 + 456*m

set_option maxHeartbeats 800000 in
lemma moments (ex : Exact μ l) (hr : ∀ i, conj (l i) = l i)
    (s : Finset ι) (k : ℕ) (hk : k ≤ 5) :
    μ.avg (powerSum l s ^ k) = moment s.card k := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    interval_cases k <;> norm_num [powerSum, amp, moment]
  | @insert i s hi ih =>
    rw [next_moment ex hr s i hi k hk, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    rw [sum_congr (s₂ := range (k+1))
      (g := fun a => (k.choose a : ℂ)^2 * moment s.card (k-a)) rfl
      (fun a _ => congrArg (fun z : ℂ => (k.choose a : ℂ)^2 * z) (ih (k-a) (by omega)))]
    interval_cases k <;> norm_num [moment, sum_range_succ, Nat.choose] <;> ring

end PathMixing
