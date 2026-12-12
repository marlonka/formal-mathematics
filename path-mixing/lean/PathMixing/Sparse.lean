module

public import PathMixing.Roots

@[expose] public section
noncomputable section
namespace PathMixing
open Finset Complex
open scoped Classical ComplexConjugate

/-- A nonzero common value can be attained by only one term in each fiber.
Otherwise subtracting a singleton would yield a forbidden small relation. -/
lemma compare_singleton {p d : ℕ} (h11 : 11 ≤ p) (hpd : p.Coprime d)
    (hr : Rough d) (ih : Sparse d) (t : Finset ℂ) (f : ℂ → ℤ)
    (ht : ∀ z ∈ t, z^d = 1) (hn : ∀ z ∈ t, f z ≠ 0) (hc : t.card + p ≤ 21)
    {u : ℂ} (hu : u^d = 1) (a : ℤ) (he : coeffSum t f 1 = a * u) :
    t.card ≤ 1 := by
  let g (z : ℂ) := (if z ∈ t then f z else 0) - (if z = u then a else 0)
  let r := insert u t
  let s := r.filter (fun z => g z ≠ 0)
  have he' : coeffSum s g 1 = 0 := by
    have H : (r.filter (· ∈ t)) = t := by ext z; simp [r]
    unfold coeffSum
    rw [sum_subset (s₁ := s) (s₂ := r) (filter_subset _ _)]
    · simp only [g, Int.cast_sub, apply_ite Int.cast, Int.cast_zero, pow_one, sub_mul,
        ite_mul, zero_mul, sum_sub_distrib, ← sum_filter, H]
      rw [sum_filter]
      simpa [r, coeffSum] using sub_eq_zero.mpr he
    · intro z hz h
      have hh : g z = 0 := by simpa [s, hz] using h
      simp [hh]
  have hs : s = ∅ := by
    by_contra h
    have hc' : s.card ≤ t.card + 1 := (card_filter_le _ _).trans (card_insert_le _ _)
    have H := ih s g (by
      intro z hz
      rcases mem_insert.mp (mem_filter.mp hz).1 with rfl | hz'
      · exact hu
      · exact ht z hz') (fun _ hz => (mem_filter.mp hz).2) he'
        (ne_empty_iff_nonempty.mp h) (by omega)
    have hmin := hr _ H.1 H.2
    have hp : s.card = p := by omega
    exact (by have := hpd.eq_one_of_dvd (hp ▸ H.2); omega)
  have allU (z : ℂ) (hz : z ∈ t) : z = u := by
    by_contra h
    have hh : z ∈ s := mem_filter.mpr ⟨mem_insert_of_mem hz, by simp [g, hz, h, hn z hz]⟩
    simp [hs] at hh
  exact card_le_one.mpr (fun z hz w hw => (allU z hz).trans (allU w hw).symm)

lemma uniform_fibers {p d b : ℕ} (hp : p.Prime) (h11 : 11 ≤ p) (hpd : p.Coprime d)
    (hk : p ∣ 1+d*b) (hr : Rough d) (ih : Sparse d)
    {s : Finset ℂ} {c : ℂ → ℤ} (hs : ∀ z ∈ s, z^(d*p) = 1)
    (hn : ∀ z ∈ s, c z ≠ 0) (hc : s.card ≤ 20)
    {A : ℂ} (ha : A ≠ 0) (he : ∀ y : ℂ, y^p = 1 → coeffSum (fiber s d y) c 1 * y^b = A) :
    s.card = p := by
  let Y := Polynomial.nthRootsFinset p (1:ℂ)
  have sizeY : Y.card = p := (Complex.isPrimitiveRoot_exp p hp.ne_zero).card_nthRootsFinset
  have memY (y : ℂ) : y ∈ Y ↔ y ^ p = 1 := Polynomial.mem_nthRootsFinset hp.pos _
  have ny {y : ℂ} (hy : y ∈ Y) : y^b ≠ 0 := by
    apply pow_ne_zero
    rintro rfl
    simpa [zero_pow hp.ne_zero] using (memY 0).mp hy
  let t (y : ℂ) := (fiber s d y).image (· * y^b)
  let f (y u : ℂ) := c (u / y^b)
  have ev (y : ℂ) (hy : y ∈ Y) : coeffSum (t y) (f y) 1 = A :=
    (rescale _ _ (ny hy)).trans (he y ((memY y).mp hy))
  have root (y : ℂ) (u : ℂ) (hu : u ∈ t y) : u^d = 1 := by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hu
    obtain ⟨hz', rfl⟩ := mem_filter.mp hz
    obtain ⟨a, ha'⟩ := hk
    rw [← pow_mul, show z * z^(d*b) = z^(1+d*b) by rw [pow_add, pow_one], ha', ← pow_mul,
        show p * a * d = d * p * a by ring, pow_mul, hs z hz', one_pow]
  have nn (y : ℂ) (hy : y ∈ Y) (u : ℂ) (hu : u ∈ t y) : f y u ≠ 0 := by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hu
    unfold f
    rw [mul_div_cancel_right₀ _ (ny hy)]
    exact hn z (mem_filter.mp hz).1
  have total : ∑ y ∈ Y, (t y).card = s.card := by
    have H := sum_fiberwise_of_maps_to (s := s) (t := Y) (g := fun z => z^d)
      (fun z hz => (memY _).mpr (by rw [← pow_mul, hs z hz])) (fun _ => 1 : ℂ → ℕ)
    simp only [← card_eq_sum_ones] at H
    refine Eq.trans (sum_congr rfl ?_) H
    exact fun y hy => card_image_of_injOn (fun _ _ _ _ h => mul_right_cancel₀ (ny hy) h)
  have lb (y : ℂ) (hy : y ∈ Y) : 1 ≤ (t y).card := by
    by_contra! h
    have h0 := card_eq_zero.mp (show (t y).card = 0 by omega)
    exact ha (by simpa [h0, coeffSum] using (ev y hy).symm)
  obtain ⟨y₀, hy₀, lt⟩ := exists_lt_of_sum_lt (s := Y) (f := fun y => (t y).card)
    (g := fun _ => 2) (by rw [total, sum_const, sizeY, smul_eq_mul]; omega)
  obtain ⟨u, hu⟩ := card_eq_one.mp (show (t y₀).card = 1 by have := lb y₀ hy₀; omega)
  have ru := root y₀ u (by rw [hu]; simp)
  have eu : A = (f y₀ u : ℂ) * u := by simpa [hu, coeffSum] using (ev y₀ hy₀).symm
  have eq (y : ℂ) (hy : y ∈ Y) : (t y).card = 1 := by
    have bound : (t y).card + p ≤ 21 := by
      have low := sum_le_sum (s := Y.erase y) (f := fun _ => 1)
        (g := fun a => (t a).card) (fun a h => lb a (mem_of_mem_erase h))
      rw [← card_eq_sum_ones, card_erase_of_mem hy, sizeY] at low
      rw [← add_sum_erase _ _ hy] at total
      omega
    exact le_antisymm (compare_singleton h11 hpd hr ih _ _ (root y) (nn y hy)
      bound ru _ ((ev y hy).trans eu)) (lb y hy)
  rw [← total, sum_congr rfl eq, ← card_eq_sum_ones, sizeY]

theorem sparse_roots (n : ℕ) (hn : 0 < n) (hr : Rough n) : Sparse n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s c hs hnz he hne hc
    obtain ⟨x, hx⟩ := hne
    by_cases h : n = 1
    · have h1 (z : ℂ) (hz : z ∈ s) : z = 1 := by simpa [h] using hs z hz
      have hh : s = {x} := by
        ext z
        rw [mem_singleton]
        exact ⟨fun hz => (h1 z hz).trans (h1 x hx).symm, by rintro rfl; exact hx⟩
      have hx' := hnz x hx
      rw [hh, coeffSum, sum_singleton] at he
      exact False.elim ((mul_ne_zero (show (c x : ℂ) ≠ 0 by exact_mod_cast hx')
        (pow_ne_zero _ (by rw [h1 x hx]; norm_num))) he)
    obtain ⟨p, hp, d, heq⟩ := Nat.exists_prime_and_dvd h
    rw [Nat.mul_comm] at heq
    subst n
    have hd : 0 < d := Nat.pos_of_mul_pos_right hn
    have hdp : d ∣ d * p := dvd_mul_right _ _
    have hpd : p ∣ d * p := dvd_mul_left _ _
    have h11 := hr p hp hpd
    have hr' : Rough d := fun a ha hv => hr a ha (hv.trans hdp)
    have ih' := ih d (by nlinarith) hd hr'
    by_cases hb : ∃ b < p, coeffSum s c (1+d*b) ≠ 0
    · obtain ⟨b, hb, hbad⟩ := hb
      obtain ⟨hco, hk, hval⟩ := exceptional hp hd hs he hb hbad
      have hp0 : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
      rw [uniform_fibers hp h11 hco hk hr' ih' hs hnz hc (div_ne_zero hbad hp0) hval]
      exact ⟨hp, hpd⟩
    push Not at hb
    have key (z : ℂ) (hz : z ∈ s) :
        (fiber s d (z^d)).card.Prime ∧ (fiber s d (z^d)).card ∣ d := by
      apply zero_fiber hp.pos hd ih' hs hnz hc hz
      have ho := orthogonal (c := c) hp.pos hs (y := z^d) (by rw [← pow_mul, hs z hz])
      rw [sum_eq_zero (fun b h => by rw [hb b (mem_range.mp h), zero_mul])] at ho
      exact (mul_eq_zero.mp ho.symm).resolve_left (by exact_mod_cast hp.ne_zero)
    have hsize (z : ℂ) (hz : z ∈ s) : 11 ≤ (fiber s d (z^d)).card :=
      hr' _ (key z hz).1 (key z hz).2
    have eq : fiber s d (x^d) = s := by
      refine Subset.antisymm (filter_subset _ _) ?_
      intro z hz
      refine mem_filter.mpr ⟨hz, ?_⟩
      by_contra hne
      have dis : Disjoint (fiber s d (z^d)) (fiber s d (x^d)) :=
        disjoint_left.mpr fun _ h₁ h₂ =>
          hne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
      have H := card_le_card (union_subset (show fiber s d (z^d) ⊆ s from filter_subset _ _)
        (show fiber s d (x^d) ⊆ s from filter_subset _ _))
      rw [card_union_of_disjoint dis] at H
      have := hsize z hz
      have := hsize x hx
      omega
    have H := key x hx
    rw [eq] at H
    exact ⟨H.1, H.2.trans hdp⟩

lemma rough_of_coprime {n : ℕ} (h : n.Coprime 210) : Rough n := by
  intro p hp hdiv
  have hn := hp.coprime_iff_not_dvd.mp (h.of_dvd_left hdiv)
  by_contra! hlt
  interval_cases p <;> first | exact hn (by decide) | exact absurd hp (by decide)

end PathMixing
