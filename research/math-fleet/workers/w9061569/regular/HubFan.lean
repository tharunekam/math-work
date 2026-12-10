import Mathlib

namespace Erdos552

/-- Exterior neighborhoods of vertices sharing one hub are disjoint in a codegree-one graph. -/
theorem hub_fan_pairwise_disjoint {V : Type*} [DecidableEq V]
    (A : V → V → Prop) [DecidableRel A]
    (hc4 : ∀ {x y a b : V}, x ≠ y → A x a → A y a → A x b → A y b → a = b)
    (h : V) (X T : Finset V) (hX : ∀ x ∈ X, A x h) (hhT : h ∉ T) :
    (↑X : Set V).PairwiseDisjoint (fun x => T.filter (A x)) := by
  intro x hx y hy hxy
  change Disjoint (T.filter (A x)) (T.filter (A y))
  rw [Finset.disjoint_left]
  intro z hzx hzy
  have hz : z ∈ T := (Finset.mem_filter.mp hzx).1
  have he : h = z := hc4 hxy (hX x (by simpa using hx)) (hX y (by simpa using hy))
    (Finset.mem_filter.mp hzx).2 (Finset.mem_filter.mp hzy).2
  subst z
  exact hhT hz

/-- Exact exterior fan ledger: each covered exterior vertex has a unique witness. -/
theorem hub_fan_exact_count {V : Type*} [DecidableEq V]
    (A : V → V → Prop) [DecidableRel A] (hs : Symmetric A)
    (hc4 : ∀ {x y a b : V}, x ≠ y → A x a → A y a → A x b → A y b → a = b)
    (v h : V) (H T X U : Finset V) (hhT : h ∉ T)
    (hvT : ∀ y ∈ T, ¬ A v y)
    (hHT : ∀ x ∈ H, ∀ y ∈ T, ¬ A x y)
    (hX : ∀ x, x ∈ X ↔ A h x ∧ x ≠ v ∧ x ∉ H)
    (hU : ∀ y, y ∈ U ↔ y ∈ T ∧ ∃ x, A h x ∧ A y x) :
    ∑ x ∈ X, (T.filter (A x)).card = U.card := by
  have hd := hub_fan_pairwise_disjoint A hc4 h X T
    (fun x hx => hs ((hX x).mp hx).1) hhT
  have he : X.biUnion (fun x => T.filter (A x)) = U := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, hxy⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨hyT, hxy⟩ := Finset.mem_filter.mp hxy
      exact (hU y).mpr ⟨hyT, x, ((hX x).mp hx).1, hs hxy⟩
    · intro hy
      obtain ⟨hyT, x, hhx, hyx⟩ := (hU y).mp hy
      have hxv : x ≠ v := by
        intro heq
        subst x
        exact hvT y hyT (hs hyx)
      have hxH : x ∉ H := fun hx => hHT x hx y hyT (hs hyx)
      exact Finset.mem_biUnion.mpr ⟨x, (hX x).mpr ⟨hhx, hxv, hxH⟩,
        Finset.mem_filter.mpr ⟨hyT, hs hyx⟩⟩
  rw [← Finset.card_biUnion hd, he]

/-- Sum of leaf demands in matched hubs bounds the remaining ordinary surplus. -/
theorem hub_fan_matching_tradeoff (q a t I D B R : ℤ)
    (hI : 0 ≤ 1+I) (hB : B ≤ 2*R)
    (hcap : (1+I)*(a*(q-D)-B) ≤ a*(I*q-t+a)) :
    a*(q-a-((1+I)*D-t)) ≤ 2*(1+I)*R := by
  calc
    a*(q-a-((1+I)*D-t)) =
        (1+I)*(a*(q-D)-B)-a*(I*q-t+a)+(1+I)*B := by ring
    _ ≤ (1+I)*B := by linarith only [hcap]
    _ ≤ (1+I)*(2*R) := mul_le_mul_of_nonneg_left hB hI
    _ = 2*(1+I)*R := by ring

/-- Small matching branch: its size is controlled by ordinary surplus. -/
theorem hub_fan_small_branch (q a C R I : ℤ)
    (ha : 0 ≤ a) (hsmall : 2*a ≤ q) (hC : 4*C ≤ q)
    (htrade : a*(q-a-C) ≤ 2*(1+I)*R) : a*q ≤ 8*(1+I)*R := by
  have h : 0 ≤ 3*q-4*a-4*C := by omega
  have hm := mul_nonneg ha h
  nlinarith only [htrade, hm]

/-- Large matching branch: its unmatched count is controlled by surplus. -/
theorem hub_fan_large_branch (q a C R I : ℤ)
    (hq : 0 ≤ q) (hlarge : q ≤ 2*a) (hR : 0 ≤ R) (hI : 0 ≤ 1+I)
    (htrade : a*(q-a-C) ≤ 2*(1+I)*R) :
    q*(q-a-C) ≤ 4*(1+I)*R := by
  by_cases h : 0 ≤ q-a-C
  · have hm := mul_nonneg (sub_nonneg.mpr hlarge) h
    nlinarith only [htrade, hm]
  · have hm := mul_nonpos_of_nonneg_of_nonpos hq (le_of_not_ge h)
    have hr := mul_nonneg hI hR
    nlinarith only [hm, hr]

/-- The odd heavy vertex has an odd unmatched count, improving its bound by one. -/
theorem hub_fan_odd_unmatched (q a b U : ℤ)
    (hq : Even q) (ha : Even a) (hb : Even b)
    (hU : U=q+1-a) (hle : q-(b+1) ≤ a) : U ≤ b+1 := by
  obtain ⟨x, hx⟩ := hq
  obtain ⟨y, hy⟩ := ha
  obtain ⟨z, hz⟩ := hb
  omega

/-- The generic matched hub at the boundary gives the even-heavy unmatched bound. -/
theorem hub_fan_even_heavy_bound (q t b s a r U : ℤ)
    (hs : 2*(s-1)=2*t+2*t*b+b)
    (hr : q+t+(t-2)*b-s+1 ≤ r)
    (hcap : 2*r ≤ q-t+a) (hU : U=q-a) : U ≤ 5*b-t := by
  nlinarith only [hs, hr, hcap, hU]

end Erdos552

#print axioms Erdos552.hub_fan_pairwise_disjoint
#print axioms Erdos552.hub_fan_exact_count
#print axioms Erdos552.hub_fan_matching_tradeoff
#print axioms Erdos552.hub_fan_small_branch
#print axioms Erdos552.hub_fan_large_branch
#print axioms Erdos552.hub_fan_odd_unmatched
#print axioms Erdos552.hub_fan_even_heavy_bound
