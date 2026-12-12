module

public import PathMixing.Sampling
public import Mathlib.Analysis.Complex.IsIntegral
public import Mathlib.NumberTheory.Transcendental.Lindemann.Basic

@[expose] public section
noncomputable section
namespace PathMixing
open Finset Complex
open scoped ComplexConjugate

variable {ι : Type} [Fintype ι]

def wt (v : ι → ℤ) := ∑ i, (v i).natAbs

def freq (l : ι → ℂ) (v : ι → ℤ) := ∑ i, (v i : ℂ) * l i

def charWave (l : ι → ℂ) (v : ι → ℤ) := wave (exp (freq l v * I))

def phase (l : ι → ℂ) (i : ι) := wave (exp (l i * I))

def Exact (μ : Law) (l : ι → ℂ) : Prop :=
  ∀ v : ι → ℤ, wt v ≤ 10 → v ≠ 0 → μ.avg (charWave l v) = 0

def ShortFree (l : ι → ℂ) : Prop :=
  ∀ v : ι → ℤ, wt v ≤ 10 → freq l v = 0 → v = 0

lemma wt_add (u v : ι → ℤ) : wt (u + v) ≤ wt u + wt v := by
  unfold wt
  rw [← sum_add_distrib]
  exact sum_le_sum (fun i _ => Int.natAbs_add_le _ _)

lemma wt_neg (u : ι → ℤ) : wt (-u) = wt u := by simp [wt]

@[simp] lemma char_zero (l : ι → ℂ) : charWave l 0 = 1 := by
  funext t
  simp [charWave, wave, freq]

lemma char_add (l : ι → ℂ) (u v : ι → ℤ) :
    charWave l (u + v) = charWave l u * charWave l v := by
  funext t
  simp [charWave, wave, freq, add_mul, sum_add_distrib, exp_add, mul_pow]

lemma char_neg (l : ι → ℂ) (hr : ∀ i, conj (l i) = l i) (u : ι → ℤ) :
    charWave l (-u) = star (charWave l u) := by
  funext t
  simp [charWave, wave, freq, ← exp_conj, hr, Finset.sum_neg_distrib]

lemma exact_exists (l : ι → ℂ) (hr : ∀ i, conj (l i) = l i)
    (hi : ∀ i, IsIntegral ℤ (l i)) (hf : ShortFree l) :
    ∃ μ : Law, Exact μ l := by
  classical
  let box : Finset (ι → ℤ) := Fintype.piFinset (fun _ => Icc (-10) 10)
  let c := fun v => exp (freq l v * I)
  have hc : ∀ z ∈ box.image c, ‖z‖ = 1 := by
    intro z hz
    obtain ⟨v, _, rfl⟩ := mem_image.mp hz
    have hu : conj (freq l v) = freq l v := by simp [freq, hr]
    have him : (freq l v).im = 0 := by
      have := congrArg Complex.im hu
      simp only [Complex.conj_im] at this
      linarith
    simp [c, Complex.norm_exp, him]
  obtain ⟨μ, hμ⟩ := exact_quadrature _ hc
  refine ⟨μ, fun v hv hne => hμ (c v) (mem_image_of_mem c ?_) ?_⟩
  · apply Fintype.mem_piFinset.mpr
    intro i
    have hl : (v i).natAbs ≤ wt v :=
      single_le_sum (f := fun j => (v j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [mem_Icc]
    omega
  · have hn : freq l v * I ≠ 0 :=
      mul_ne_zero (fun hz => hne (hf v hv hz)) I_ne_zero
    have ha : IsIntegral ℤ (freq l v) :=
      IsIntegral.sum _ fun i _ => (isIntegral_intCast _).mul (hi i)
    have ht := Complex.transcendental_exp hn (ha.mul (Complex.isIntegral_I ℤ)).isAlgebraic
    intro he
    unfold c at he
    rw [he] at ht
    exact ht isAlgebraic_one

lemma Exact.rename {μ : Law} {l : ι → ℂ} (h : Exact μ l) (e : Equiv.Perm ι) :
    Exact μ (l ∘ e) := by
  intro v hv hn
  let u := v ∘ e.symm
  have hw : wt u = wt v := Fintype.sum_equiv e.symm _ _ (by intro i; simp [u])
  have he : freq (l ∘ e) v = freq l u :=
    Fintype.sum_equiv e _ _ (by intro i; simp [u])
  unfold charWave
  rw [he]
  refine h u (hw ▸ hv) (fun hz => hn ?_)
  funext i
  simpa [u] using congrFun hz (e i)

variable [DecidableEq ι]

def delta (i : ι) (k : ℤ) : ι → ℤ := fun j => if j = i then k else 0

omit [Fintype ι] in
@[simp] lemma delta_at (i j : ι) (k : ℤ) : delta i k j = if j = i then k else 0 :=
  rfl

@[simp] lemma wt_delta (i : ι) (k : ℤ) : wt (delta i k) = k.natAbs := by
  simp [wt, apply_ite Int.natAbs]

@[simp] lemma sum_delta (i : ι) (k : ℤ) : ∑ j, delta i k j = k := by simp

lemma char_delta (l : ι → ℂ) (i : ι) (k : ℕ) :
    charWave l (delta i k) = phase l i ^ k := by
  funext t
  simp [charWave, freq, phase, wave, ite_mul, mul_assoc, Complex.exp_natCast_mul, pow_right_comm]

lemma char_delta_neg (l : ι → ℂ) (hr : ∀ i, conj (l i) = l i) (i : ι) (k : ℕ) :
    charWave l (delta i (-(k : ℤ))) = star (phase l i) ^ k := by
  have h : delta i (-(k : ℤ)) = -delta i (k : ℤ) := by
    funext j
    by_cases h : j = i <;> simp [h]
  rw [h, char_neg l hr, char_delta, star_pow]

end PathMixing
