import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R3_H2_R1

/-! # A common triangular gap budget for disjoint marked progressions

The one-block input is the canonical SidonDoubling.annulus_population_reserve.
The dyadic specialization uses the actual consecutive endpoint counts. -/

namespace W96PeakBudget

open Finset
open scoped Classical

/-- Disjoint families of positive labels share the triangular budget. -/
theorem gap_families_budget {ι : Type*} (I : Finset ι) (D : ι → Finset ℕ) (h : ℕ)
    (pos : ∀ i ∈ I, ∀ d ∈ D i, 0 < d)
    (unique : ∀ i ∈ I, ∀ j ∈ I, ∀ d ∈ D i, d ∈ D j → i = j) :
    (∑ i ∈ I, ∑ d ∈ D i, (h-d)) ≤ h.choose 2 := by
  classical
  let U := I.sigma (fun i => (D i).sigma (fun d => range (h-d)))
  let V := ((range h) ×ˢ (range h)).filter (fun p => p.1 < p.2)
  let encode (x : Σ _ : ι, Σ _ : ℕ, ℕ) : ℕ × ℕ := (x.2.2, x.2.2 + x.2.1)
  have cap : U.card ≤ V.card := by
    apply card_le_card_of_injOn encode
    · rintro ⟨i,d,z⟩ hx
      simp only [U, mem_coe, mem_sigma, mem_range] at hx
      obtain ⟨hi,hd,hz⟩ := hx
      have hp := pos i hi d hd
      simp only [V, encode, mem_coe, mem_filter, mem_product, mem_range]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨i,d,z⟩ hx ⟨j,e,t⟩ hy eqn
      simp only [U, mem_coe, mem_sigma, mem_range] at hx hy
      change (z,z+d) = (t,t+e) at eqn
      obtain ⟨rfl,he⟩ := Prod.mk.inj eqn
      have : d = e := by omega
      subst e
      obtain rfl := unique i hx.1 j hy.1 d hx.2.1 hy.2.1
      rfl
  simpa [U, V, card_sigma, card_product_filter_lt] using cap

/-- Each block consists of the marks base i + q*x with x in E i.
An integer denominator C supports exact inverse-width weights. -/
theorem progression_population_budget {ι : Type*} (I : Finset ι) (A : Set ℕ)
    (sid : IsSidon A) (E : ι → Finset ℕ) (base u width weight : ι → ℕ)
    (q h C : ℕ) (hq : 0 < q) (hh : 0 < h)
    (inside : ∀ i ∈ I, ∀ x ∈ E i, u i ≤ x ∧ x < u i + width i)
    (marks : ∀ i ∈ I, ∀ x ∈ E i, base i + q*x ∈ A)
    (apart : ∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ E i, ∀ y ∈ E j,
      base i + q*x = base j + q*y → i = j)
    (weights : ∀ i ∈ I, weight i * (width i + h - 1) ≤ C) :
    (∑ i ∈ I, weight i * (h * (E i).card)^2) ≤
      C * (h * (∑ i ∈ I, (E i).card) + 2 * h.choose 2) := by
  classical
  let D (i : ι) := (Ico 1 h).filter
    (fun d => ∃ x ∈ E i, ∃ y ∈ E i, x < y ∧ y-x = d)
  have gap (i : ι) {d : ℕ} (hd : d ∈ D i) :
      ∃ x ∈ E i, ∃ y ∈ E i, x < y ∧ y-x = d := (mem_filter.mp hd).2
  have pos : ∀ i ∈ I, ∀ d ∈ D i, 0 < d := by
    intro i _ d hd
    exact (mem_Ico.mp (mem_filter.mp hd).1).1
  have unique : ∀ i ∈ I, ∀ j ∈ I, ∀ d ∈ D i, d ∈ D j → i = j := by
    intro i hi j hj d hdi hdj
    obtain ⟨a,ha,b,hb,hab,hd⟩ := gap i hdi
    obtain ⟨x,hx,y,hy,hxy,he⟩ := gap j hdj
    have same : b + x = y + a := by omega
    have mulsame := congrArg (q * ·) same
    simp only [Nat.mul_add] at mulsame
    have pairs : (base i + q*b) + (base j + q*x) =
        (base j + q*y) + (base i + q*a) := by omega
    rcases sid _ (marks i hi b hb) _ (marks j hj y hy)
        _ (marks j hj x hx) _ (marks i hi a ha) pairs with hpair | hpair
    · exact apart i hi j hj b hb y hy hpair.1
    · have larger := Nat.mul_lt_mul_of_pos_left hab hq
      have impossible := hpair.1
      omega
  have localSid (i : ι) (hi : i ∈ I) : IsSidon (E i : Set ℕ) := by
    intro a ha b hb c hc d hd eqn
    have scaled := congrArg (q * ·) eqn
    simp only [Nat.mul_add] at scaled
    have eqn' : (base i + q*a) + (base i + q*c) =
        (base i + q*b) + (base i + q*d) := by omega
    have inj {x y : ℕ} (eq : base i + q*x = base i + q*y) : x = y :=
      Nat.eq_of_mul_eq_mul_left hq (by omega)
    rcases sid _ (marks i hi a ha) _ (marks i hi b hb)
        _ (marks i hi c hc) _ (marks i hi d hd) eqn' with hpair | hpair
    · exact Or.inl ⟨inj hpair.1, inj hpair.2⟩
    · exact Or.inr ⟨inj hpair.1, inj hpair.2⟩
  let reserve (i : ι) := ∑ d ∈ D i, (h-d)
  have fit (i : ι) (hi : i ∈ I) : weight i * (h * (E i).card)^2 ≤
      C * (h * (E i).card + 2 * reserve i) := by
    have pop := SidonDoubling.annulus_population_reserve (E i) (D i)
      (u i) (width i) h hh (inside i hi) (localSid i hi) (by
        intro a ha b hb hab small
        exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, small⟩,a,ha,b,hb,hab,rfl⟩)
    calc
      _ ≤ weight i * ((width i + h - 1) *
          (h * (E i).card + 2 * reserve i)) := Nat.mul_le_mul_left _ pop
      _ = (weight i * (width i + h - 1)) *
          (h * (E i).card + 2 * reserve i) := (Nat.mul_assoc ..).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (weights i hi)
  have tot : (∑ i ∈ I, reserve i) ≤ h.choose 2 := gap_families_budget I D h pos unique
  calc
    _ ≤ ∑ i ∈ I, C * (h * (E i).card + 2 * reserve i) := sum_le_sum fit
    _ = C * (h * (∑ i ∈ I, (E i).card) + 2 * ∑ i ∈ I, reserve i) := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ tot) _)

/-- Consecutive cumulative counts give the exact populations of disjoint
shells. An arbitrary selection of shell indices can be charged. -/
theorem cutoff_population_budget (S : Finset ℕ) (sid : IsSidon (S : Set ℕ))
    (I : Finset ℕ) (cut weight : ℕ → ℕ) (inc : StrictMono cut)
    (h C : ℕ) (hh : 0 < h)
    (weights : ∀ i ∈ I, weight i * (cut (i+1)-cut i + h-1) ≤ C) :
    let count := fun x => (S.filter (· ≤ x)).card
    (∑ i ∈ I, weight i * (h * (count (cut (i+1)) - count (cut i)))^2) ≤
      C * (h * (∑ i ∈ I, (count (cut (i+1)) - count (cut i))) + 2 * h.choose 2) := by
  classical
  let E (i : ℕ) := S.filter (fun x => cut i < x ∧ x ≤ cut (i+1))
  have diff (i : ℕ) : (E i).card =
      (S.filter (· ≤ cut (i+1))).card - (S.filter (· ≤ cut i)).card := by
    have sub : S.filter (· ≤ cut i) ⊆ S.filter (· ≤ cut (i+1)) := by
      intro x hx
      obtain ⟨hx, hle⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx, hle.trans (inc (Nat.lt_succ_self i)).le⟩
    have sets : E i = (S.filter (· ≤ cut (i+1))) \ (S.filter (· ≤ cut i)) := by
      ext x
      by_cases hx : x ∈ S <;> simp [E, hx, and_comm]
    rw [sets, card_sdiff_of_subset sub]
  have inside (i : ℕ) (_ : i ∈ I) (x : ℕ) (hx : x ∈ E i) :
      cut i+1 ≤ x ∧ x < (cut i+1)+(cut (i+1)-cut i) := by
    obtain ⟨_, low, high⟩ := mem_filter.mp hx
    omega
  have marks (i : ℕ) (_ : i ∈ I) (x : ℕ) (hx : x ∈ E i) : 0+1*x ∈ (S : Set ℕ) := by
    simpa using (mem_filter.mp hx).1
  have apart (i : ℕ) (_ : i ∈ I) (j : ℕ) (_ : j ∈ I)
      (x : ℕ) (hx : x ∈ E i) (y : ℕ) (hy : y ∈ E j)
      (eqn : 0+1*x=0+1*y) : i=j := by
    obtain ⟨_, xlow, xhigh⟩ := mem_filter.mp hx
    obtain ⟨_, ylow, yhigh⟩ := mem_filter.mp hy
    have xy : x=y := by simpa using eqn
    rcases lt_trichotomy i j with hij | hij | hij
    · have := inc.monotone (show i+1 ≤ j by omega)
      omega
    · exact hij
    · have := inc.monotone (show j+1 ≤ i by omega)
      omega
  have result := progression_population_budget I (S : Set ℕ) sid E (fun _ => 0)
    (fun i => cut i+1) (fun i => cut (i+1)-cut i) weight 1 h C
    (by decide) hh inside marks apart weights
  simpa only [diff] using result

/-- Zero followed by the dyadic endpoints from exponent j onward. -/
def dyadicCut (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => 2^(j+k)

theorem dyadicCut_strictMono (j : ℕ) : StrictMono (dyadicCut j) := by
  apply strictMono_nat_of_lt_succ
  intro k
  cases k with
  | zero => simp [dyadicCut]
  | succ k =>
    simp only [dyadicCut, Nat.add_succ, pow_succ]
    have : 0 < (2:ℕ)^(j+k) := by positivity
    omega

/-- Exact finite dyadic budget, including the positive initial prefix at index
zero and any collection of subsequent shells. -/
theorem dyadic_population_budget (S : Finset ℕ) (sid : IsSidon (S : Set ℕ))
    (I : Finset ℕ) (j : ℕ) (weight : ℕ → ℕ) (h C : ℕ) (hh : 0 < h)
    (weights : ∀ i ∈ I, weight i *
      (dyadicCut j (i+1)-dyadicCut j i + h-1) ≤ C) :
    let count := fun x => (S.filter (· ≤ x)).card
    (∑ i ∈ I, weight i * (h * (count (dyadicCut j (i+1)) - count (dyadicCut j i)))^2) ≤
      C * (h * (∑ i ∈ I, (count (dyadicCut j (i+1)) - count (dyadicCut j i))) +
      2 * h.choose 2) :=
  cutoff_population_budget S sid I (dyadicCut j) weight (dyadicCut_strictMono j) h C hh weights

end W96PeakBudget
