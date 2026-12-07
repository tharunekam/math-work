module
prelude
public import FormalConjectures.ErdosProblems.«41»
public import ForwardAnchorBands
public import CofinalZeroRatio
public import DisjointPairTranslations
public import DisjointPairPrice
public import Mathlib.Data.Finset.Prod

@[expose] public section
namespace Erdos41.OriginalDisjointPairWidth
open Set Filter

structure Matching (A : Set Nat) (k base width : Nat) where
  low : Fin k → Nat
  high : Fin k → Nat
  sites : ∀ i,low i∈A ∧ high i∈A
  distinct : ∀ i,low i≠high i
  apart : ∀ i j,i≠j → low i≠low j ∧ low i≠high j ∧ high i≠low j ∧ high i≠high j
  span : ∀ i,base≤low i+high i ∧ low i+high i≤base+width

/-- The complete original physical count translates disjointly by every marked pair sum. -/
theorem finite (A : Set Nat) (B : NtupleCondition A 3) (k base width X : Nat)
    (F : Matching A k base width) : k*(A∩Icc 1 X).ncard≤width+X := by
  classical
  let pairs := (Finset.univ : Finset (Fin k)).product (ForwardAnchorBands.sites A X)
  have bound := DisjointPairTranslations.packing (UnfoldedMixedShellCharge.unique A B)
    F.low F.high F.sites F.distinct F.apart pairs.toList (Finset.nodup_toList _) base width X (by
      intro r hr
      have mem := Finset.mem_product.mp (Finset.mem_toList.mp hr)
      obtain ⟨old,positive,small⟩ := (ForwardAnchorBands.member A X r.2).mp mem.2
      exact ⟨old,positive,small,(F.span r.1).1,(F.span r.1).2⟩)
  simpa only [pairs,Finset.length_toList,Finset.card_product,Finset.card_univ,Fintype.card_fin,
    ForwardAnchorBands.card] using bound

/-- Arbitrarily cofinal close-reflection matchings of unbounded normalized size force
the original real counting liminf to vanish, with no infinitude hypothesis. -/
theorem zero (A : Set Nat) (B : NtupleCondition A 3)
    (rich : ∀ p n : Nat,0<p → ∃ W k base,n≤W ∧ 8*p*W^2<k^3 ∧ Nonempty (Matching A k base W)) :
    atTop.liminf (fun X : Nat => (A∩Icc 1 X).ncard/(X:ℝ)^(1/3:ℝ))=0 := by
  apply CofinalZeroRatio.zero
  intro p pp n
  obtain ⟨W,k,base,late,big,⟨F⟩⟩ := rich p (n+1) pp
  have budget := finite A B k base W W F
  exact ⟨W,by omega,DisjointPairPrice.small k ((A∩Icc 1 W).ncard) W p (by omega) (by omega) big⟩

end Erdos41.OriginalDisjointPairWidth
#print axioms Erdos41.OriginalDisjointPairWidth.finite
#print axioms Erdos41.OriginalDisjointPairWidth.zero
