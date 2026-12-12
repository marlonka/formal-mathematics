module

public import PathMixing.Fourier

@[expose] public section
noncomputable section
namespace PathMixing
open Finset Complex
open scoped ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def amp (l : ι → ℂ) (s : Finset ι) := ∑ i ∈ s, phase l i

def mixed (l : ι → ℂ) (s : Finset ι) (a b : ℕ) :=
  amp l s ^ a * star (amp l s) ^ b

def inside (s : Finset ι) (a b : ℕ) (v : ι → ℤ) : Prop :=
  wt v ≤ a+b ∧ (∑ i, v i) = (a:ℤ)-b ∧ ∀ i, i ∉ s → v i = 0

lemma inside_push {s : Finset ι} {i : ι} (hi : i ∈ s)
    {a b : ℕ} {v : ι → ℤ} (h : inside s a b v) :
    inside s (a+1) b (delta i 1 + v) ∧ inside s a (b+1) (delta i (-1) + v) := by
  obtain ⟨hw, hc, h⟩ := h
  have hb (k : ℤ) := wt_add (delta i k) v
  simp only [wt_delta] at hb
  have he (k : ℤ) (j : ι) (hj : j ∉ s) : (delta i k + v) j = 0 := by
    have hji : j ≠ i := fun e => hj (e ▸ hi)
    simp [hji, h j hj]
  constructor
  · exact ⟨by have := hb 1; omega, by simp [sum_add_distrib, hc]; ring, he _⟩
  · exact ⟨by have := hb (-1); omega, by simp [sum_add_distrib, hc]; ring, he _⟩

lemma expand_compare (μ : Law) (l r : ι → ℂ) (hl : ∀ i, conj (l i) = l i)
    (hr : ∀ i, conj (r i) = r i) (s : Finset ι) (a b : ℕ) (x y : Signal)
    (h : ∀ v, inside s a b v →
      μ.avg (x * charWave l v) = μ.avg (y * charWave r v)) :
    μ.avg (x * mixed l s a b) = μ.avg (y * mixed r s a b) := by
  induction a generalizing x y with
  | zero =>
    induction b generalizing x y with
    | zero =>
      have hz : inside s 0 0 0 := by simp [inside, wt]
      simpa [mixed] using h 0 hz
    | succ b ih =>
      have step (p : ι → ℂ) (u : Signal) :
          u * mixed p s 0 (b+1) =
            ∑ i ∈ s, (u * star (phase p i)) * mixed p s 0 b := by
        simp [mixed, amp, pow_succ', mul_sum, sum_mul, star_sum, mul_assoc]
      rw [step, step, map_sum, map_sum]
      apply sum_congr rfl
      intro i hi
      apply ih
      intro v hv
      have hh := h _ (inside_push hi hv).2
      simpa only [char_add, ← Int.natCast_one, char_delta_neg l hl,
        char_delta_neg r hr, pow_one, mul_assoc] using hh
  | succ a ih =>
    have step (p : ι → ℂ) (u : Signal) :
        u * mixed p s (a+1) b = ∑ i ∈ s, (u * phase p i) * mixed p s a b := by
      simp only [mixed, pow_succ', mul_assoc]
      unfold amp
      simp only [sum_mul, mul_sum]
    rw [step, step, map_sum, map_sum]
    apply sum_congr rfl
    intro i hi
    apply ih
    intro v hv
    have hh := h _ (inside_push hi hv).1
    simpa only [char_add, ← Int.natCast_one, char_delta, pow_one, mul_assoc] using hh

lemma mixed_zero {μ : Law} {l : ι → ℂ} (ex : Exact μ l) (hr : ∀ i, conj (l i) = l i)
    {s : Finset ι} {a b : ℕ} (u : ι → ℤ) (hw : wt u + a + b ≤ 10)
    (hn : ∀ v, inside s a b v → u + v ≠ 0) :
    μ.avg (charWave l u * mixed l s a b) = 0 := by
  have h := expand_compare μ l l hr hr s a b (charWave l u) 0 (by
    intro v hv
    rw [← char_add, zero_mul, map_zero]
    exact ex _ (by have := wt_add u v; have := hv.1; omega) (hn v hv))
  simpa only [zero_mul, map_zero] using h

lemma Exact.mixed_perm {μ : Law} {l : ι → ℂ} (ex : Exact μ l)
    (hr : ∀ i, conj (l i) = l i) (e : Equiv.Perm ι) (u : ι → ℤ)
    (k : ℕ) (hw : wt u + k + k ≤ 10) :
    μ.avg (charWave l u * mixed l univ k k) =
    μ.avg (charWave (l ∘ e) u * mixed l univ k k) := by
  have h := expand_compare μ l (l ∘ e) hr (fun i => hr _) univ k k
    (charWave l u) (charWave (l ∘ e) u) (by
      intro v hv
      rw [← char_add, ← char_add]
      by_cases hz : u+v = 0
      · rw [hz, char_zero, char_zero]
      have h' : wt (u+v) ≤ 10 := by have := wt_add u v; have := hv.1; omega
      rw [ex _ h' hz, ex.rename e _ h' hz])
  have ha : amp (l ∘ e) univ = amp l univ :=
    Fintype.sum_equiv e _ _ (by intro i; rfl)
  simpa only [mixed, ha] using h

end PathMixing
