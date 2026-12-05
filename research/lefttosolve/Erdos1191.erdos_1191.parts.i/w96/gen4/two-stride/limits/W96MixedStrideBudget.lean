import W96FiniteDeletion
import Mathlib

/-! A common short-difference budget for a finite family of disjoint arithmetic
progressions with different steps. This adapts the classical translated-window
count as used in Riblet and in the canonical `SidonDoubling.annulus_population_reserve`
by @connoranderson. The physical offset Q is common to all windows. -/

namespace W96MixedStrideBudget

open Finset

private theorem square_choose (n : ℕ) : n^2 = n + 2 * n.choose 2 := by
  cases n with
  | zero => decide
  | succ k =>
    have h := Nat.choose_succ_right_eq (k+1) 1
    simp only [Nat.choose_one_right, Nat.add_one_sub_one] at h
    nlinarith

/-- Sum of squared occupancies, with the exact translate-support lengths. The
positive integers `ratio i` scale the different steps up to a common multiple Q.
The selected marks in distinct progressions must be disjoint. -/
theorem population_budget {ι : Type*} (I : Finset ι) (A : Set ℕ) (sid : IsSidon A)
    (E : ι → Finset ℕ) (base step ratio : ι → ℕ) (Q H h : ℕ)
    (hQ : 0 < Q) (hH : 0 < H) (hh : 0 < h)
    (common : ∀ i ∈ I, step i * ratio i = Q)
    (inside : ∀ i ∈ I, ∀ x ∈ E i, x < H)
    (marks : ∀ i ∈ I, ∀ x ∈ E i, base i + step i * x ∈ A)
    (apart : ∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ E i, ∀ y ∈ E j,
      base i + step i * x = base j + step j * y → i = j) :
    (∑ i ∈ I, ((E i).card : ℝ)^2 / ((H + ratio i * (h-1) : ℕ) : ℝ)) ≤
      1 - 1/(h : ℝ) + (∑ i ∈ I, ((E i).card : ℝ))/(h : ℝ) := by
  classical
  let L (i : ι) := H + ratio i * (h-1)
  let W (i : ι) (z : ℕ) := (range h).filter fun k => ∃ x ∈ E i, x + ratio i*k = z
  let pairs (s : Finset ℕ) := (s ×ˢ s).filter (fun p => p.1 < p.2)
  let budget (i : ι) := ∑ z ∈ range (L i), (W i z).card.choose 2
  have linear (i : ι) (hi : i ∈ I) : (∑ z ∈ range (L i), (W i z).card) = h*(E i).card := by
    have bij : ((E i) ×ˢ range h).card = ((range (L i)).sigma (W i)).card := by
      apply card_bij (fun x _ => (⟨x.1 + ratio i*x.2, x.2⟩ : Σ _ : ℕ, ℕ))
      · intro x hx
        obtain ⟨hxE, hxk⟩ := mem_product.mp hx
        have hk := mem_range.mp hxk
        have mul := Nat.mul_le_mul_left (ratio i) (by omega : x.2 ≤ h-1)
        have top := inside i hi _ hxE
        have inRange : x.1 + ratio i*x.2 < L i := by dsimp [L]; omega
        exact mem_sigma.mpr ⟨mem_range.mpr inRange,
          mem_filter.mpr ⟨hxk, x.1, hxE, rfl⟩⟩
      · rintro ⟨a,k⟩ _ ⟨b,l⟩ _ eqn
        have shifts : k=l := congrArg (fun v : Σ _ : ℕ, ℕ => v.2) eqn
        subst l
        have centers : a + ratio i*k = b + ratio i*k := congrArg Sigma.fst eqn
        exact Prod.ext (Nat.add_right_cancel centers) rfl
      · rintro ⟨z,k⟩ hz
        obtain ⟨hk, x, hx, eqn⟩ := mem_filter.mp (mem_sigma.mp hz).2
        change x + ratio i*k = z at eqn
        subst z
        exact ⟨(x,k), mem_product.mpr ⟨hx,hk⟩, rfl⟩
    simpa only [card_product, card_range, card_sigma, Nat.mul_comm] using bij.symm
  let T := I.sigma (fun i => (range (L i)).sigma (fun z => pairs (W i z)))
  have inject : T.card ≤ (pairs (range h)).card := by
    apply card_le_card_of_injOn (fun v : Σ _ : ι, (Σ _ : ℕ, ℕ × ℕ) => v.2.2)
    · rintro ⟨i,z,k,l⟩ hx
      have hkl := (mem_sigma.mp (mem_sigma.mp hx).2).2
      obtain ⟨hprod, hlt⟩ := mem_filter.mp hkl
      obtain ⟨hk,hl⟩ := mem_product.mp hprod
      exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hk).1, (mem_filter.mp hl).1⟩, hlt⟩
    · rintro ⟨i,z,k,l⟩ hx ⟨j,w,k',l'⟩ hy eqn
      change (k,l) = (k',l') at eqn
      cases eqn
      obtain ⟨hi, iz⟩ := mem_sigma.mp hx
      obtain ⟨hj, jw⟩ := mem_sigma.mp hy
      have hiPair := (mem_sigma.mp iz).2
      have hjPair := (mem_sigma.mp jw).2
      obtain ⟨ix, kl⟩ := mem_filter.mp hiPair
      obtain ⟨jx, _⟩ := mem_filter.mp hjPair
      obtain ⟨_, a, ha, az⟩ := mem_filter.mp (mem_product.mp ix).1
      obtain ⟨_, b, hb, bz⟩ := mem_filter.mp (mem_product.mp ix).2
      obtain ⟨_, c, hc, cw⟩ := mem_filter.mp (mem_product.mp jx).1
      obtain ⟨_, d, hd, dw⟩ := mem_filter.mp (mem_product.mp jx).2
      change a + ratio i*k = z at az
      change b + ratio i*l = z at bz
      change c + ratio j*k = w at cw
      change d + ratio j*l = w at dw
      change k < l at kl
      have first := congrArg (step i * ·) (az.trans bz.symm)
      have second := congrArg (step j * ·) (cw.trans dw.symm)
      simp only [Nat.mul_add, ← Nat.mul_assoc, common i hi] at first
      simp only [Nat.mul_add, ← Nat.mul_assoc, common j hj] at second
      have ordered : Q*k < Q*l := Nat.mul_lt_mul_of_pos_left kl hQ
      have sumEq : (base i+step i*a)+(base j+step j*d) = (base j+step j*c)+(base i+step i*b) := by
        omega
      rcases sid _ (marks i hi a ha) _ (marks j hj c hc) _ (marks j hj d hd)
          _ (marks i hi b hb) sumEq with he | he
      · obtain rfl := apart i hi j hj a ha c hc he.1
        have pos : 0 < step i := by
          by_contra! hz
          have eq0 : step i = 0 := by omega
          have eqQ := common i hi
          simp only [eq0, zero_mul] at eqQ
          omega
        have ac := Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel he.1)
        subst c
        have zw : z = w := az.symm.trans cw
        subst w
        rw [zw]
      · have same : step i*a = step i*b := Nat.add_left_cancel he.1
        have bad : Q*k = Q*l := Nat.add_left_cancel (by simpa only [same] using first)
        exact (Nat.ne_of_lt ordered bad).elim
  have total : (∑ i ∈ I, budget i) ≤ h.choose 2 := by
    simpa only [T, pairs, budget, card_sigma, card_product_filter_lt, card_range] using inject
  have one (i : ι) (hi : i ∈ I) :
      ((h : ℝ)*(E i).card)^2 / (L i : ℝ) ≤ (h : ℝ)*(E i).card+2*(budget i : ℝ) := by
    have cs := sum_mul_sq_le_sq_mul_sq (range (L i)) (fun _ => (1 : ℕ)) (fun z => (W i z).card)
    simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one, card_range, linear i hi] at cs
    have squared : (∑ z ∈ range (L i), (W i z).card^2) = h*(E i).card + 2*budget i := by
      simp_rw [square_choose]
      rw [sum_add_distrib, ← mul_sum, linear i hi]
    rw [squared] at cs
    have pos : 0 < L i := by dsimp [L]; omega
    apply (div_le_iff₀ (by exact_mod_cast pos : (0:ℝ) < L i)).mpr
    rw [mul_comm (_ + _)]
    exact_mod_cast cs
  have cap : (∑ i ∈ I, (budget i : ℝ)) ≤ (h.choose 2 : ℝ) := by exact_mod_cast total
  have triangle : 2 * (h.choose 2 : ℝ) = (h : ℝ)^2 - h := by
    have identity : (h : ℝ)^2 = h + 2*(h.choose 2 : ℝ) := by exact_mod_cast square_choose h
    linarith
  have bound := sum_le_sum one
  simp_rw [mul_pow, mul_div_assoc] at bound
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum] at bound
  have pos : (0:ℝ) < h := by exact_mod_cast hh
  suffices scaled : (h : ℝ)^2 * (∑ i ∈ I, ((E i).card : ℝ)^2/(L i : ℝ)) ≤
      (h : ℝ)^2 * (1 - 1/(h : ℝ) + (∑ i ∈ I, ((E i).card : ℝ))/(h : ℝ)) by
    by_contra! bad
    exact (not_lt_of_ge scaled) (mul_lt_mul_of_pos_left bad (by positivity))
  calc
    _ ≤ (h : ℝ)*(∑ i ∈ I, ((E i).card : ℝ)) + 2*(∑ i ∈ I, (budget i : ℝ)) := bound
    _ ≤ (h : ℝ)*(∑ i ∈ I, ((E i).card : ℝ)) + 2*(h.choose 2 : ℝ) := by linarith
    _ = _ := by rw [triangle]; field_simp; ring

end W96MixedStrideBudget
