prelude
import Support26407ChainStep
import Support26407ForestAnchors
import Support26407ChainMultipliers

/-! Disjoint anchor masks from the physical uniqueness of an ordinary supplier. -/
namespace Support26407ChainAnchors
open Support26407ChainStep

/-- The multiplier mask is the existing leaf-successor mask at k-1. -/
theorem predecessor_mask (anchors : List Nat) {k : Nat} (positive : 0 < k) :
    anchorMask k anchors = Support26407ForestAnchors.mask anchors (k-1) := by
  have value : k-1+1 = k := by omega
  induction anchors with
  | nil => rfl
  | cons a as ih => simp only [anchorMask, Support26407ForestAnchors.mask, value, ih]

private theorem mask_disjoint {a b : Nat} (ap : 0 < a) (bp : 0 < b)
    (anchors : List Nat) (noCommon : ∀ q ∈ anchors, q ∣ a → q ∣ b → False) :
    anchorMask a anchors &&& anchorMask b anchors = 0 := by
  rw [predecessor_mask _ ap, predecessor_mask _ bp]
  apply Support26407ForestAnchors.disjoint
  intro q hq h
  have ae : a-1+1=a := by omega
  have be : b-1+1=b := by omega
  rw [ae,be] at h
  exact noCommon q hq h.1 h.2

/-- Each pair stores a prior supplier vertex and the part of its successor
whose anchor divisors have already been charged. Pushing a pair implements
the same OR update as the next search node. -/
def used (anchors : List Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | h :: hs => used anchors hs ||| anchorMask h.2 anchors

theorem used_disjoint (anchors : List Nat) {k : Nat} (kp : 0 < k) (history : List (Nat × Nat))
    (positive : ∀ h ∈ history, 0 < h.2)
    (distinct : ∀ h ∈ history, ∀ q ∈ anchors, q ∣ h.2 → q ∣ k → False) :
    used anchors history &&& anchorMask k anchors = 0 := by
  induction history with
  | nil => exact Nat.zero_and _
  | cons h hs ih =>
    have before := ih (fun e he => positive e (List.mem_cons_of_mem _ he))
      (fun e he => distinct e (List.mem_cons_of_mem _ he))
    have fresh := mask_disjoint (positive h (List.mem_cons_self ..)) kp anchors
      (distinct h (List.mem_cons_self ..))
    rw [used, Nat.and_or_distrib_right, before, fresh, Nat.zero_or]

/-- At a genuine supplier edge p=kq−1, an anchor in k divides p+1.
It cannot have been charged to any distinct earlier supplier if each
ordinary anchor has a unique source in V. -/
theorem disjoint_of_unique (anchors V : List Nat) (history : List (Nat × Nat)) {p q k : Nat}
    (two : 2 ≤ k) (large : 1 < q) (edge : p = k*q-1) (current : p ∈ V)
    (old : ∀ h ∈ history, h.1 ∈ V ∧ h.1 ≠ p ∧ h.2 ∣ h.1+1)
    (unique : ∀ a ∈ anchors, ∀ x ∈ V, ∀ y ∈ V, a ∣ x+1 → a ∣ y+1 → x=y) :
    used anchors history &&& anchorMask k anchors = 0 := by
  have positive := Nat.mul_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) two)
    (Nat.lt_trans (by decide : 0 < 1) large)
  have successor : p+1 = k*q := by omega
  apply used_disjoint anchors (by omega : 0 < k) history
    (fun h prior => Nat.pos_of_dvd_of_pos (old h prior).2.2 (Nat.succ_pos _))
  intro h prior a anchor left right
  obtain ⟨mem, different, divides⟩ := old h prior
  apply different
  apply unique a anchor h.1 mem p current (Nat.dvd_trans left divides)
  rw [successor]
  exact Nat.dvd_trans right (Nat.dvd_mul_right k q)

/-- The local rule for a physical small edge in the 52 by 10 search.
The squarefree factorization supplies the finite multiplier witness,
the Euler balance supplies the ratio filter, and ordinary-supplier
uniqueness supplies anchor freshness and its state update. -/
theorem small_transition (c : Search) (s : Node) (k : Nat)
    (V known rest : List Nat) (history : List (Nat × Nat)) (xs : List Nat) {u v a b : Nat}
    (hu : 0 < u) (hv : 0 < v) (positive : ∀ p ∈ V, 0 < p)
    (part : V.Perm ((known ++ [(next c s k).q]) ++ rest))
    (balance : (u+1)*(v+1)*Force8191Euler.eulerNum V = 2*u*v*V.prod)
    (num : s.num = Force8191Euler.eulerNum known) (den : s.den = known.prod)
    (start : s.used = used c.anchors history)
    (src : ∀ h ∈ history, h.1 ∈ V ∧ h.1 ≠ (next c s k).q ∧ h.2 ∣ h.1+1)
    (unique : ∀ q ∈ c.anchors, ∀ x ∈ V, ∀ y ∈ V, q ∣ x+1 → q ∣ y+1 → x=y)
    (two : 2 ≤ k) (large : 1 < s.q) (small : k ≤ c.cutoff) (cut : c.cutoff ≤ 250000)
    (table : c.multipliers = Support26407ChainMultipliers.enumerate c.anchors 52 10 c.cutoff)
    (sub : xs.Sublist c.anchors) (pos : ∀ q ∈ xs, 0 < q)
    (nonzero : 0 < a) (form : k = 2^a * 41^b * xs.prod)
    (allowed : (next c s k).q ∉ c.forbidden) (possible : c.composite (next c s k).q = false) :
    k ∈ c.multipliers ∧ eligible c s k ∧
    (next c s k).used = used c.anchors (((next c s k).q,k)::history) := by
  have current : (next c s k).q ∈ V := part.mem_iff.mpr
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)))
  have fresh := disjoint_of_unique c.anchors V history two large
    (p := (next c s k).q) rfl current src unique
  have listed : k ∈ c.multipliers := by
    rw [table]
    exact Support26407ChainMultipliers.listed_26407 sub pos nonzero form small cut
  rw [← start] at fresh
  refine ⟨listed,
    eligible_of_physical c s k hu hv V known rest positive part balance num den allowed possible fresh,
    ?_⟩
  change s.used ||| anchorMask k c.anchors = used c.anchors history ||| anchorMask k c.anchors
  rw [start]

#print axioms small_transition
#print axioms disjoint_of_unique
end Support26407ChainAnchors
