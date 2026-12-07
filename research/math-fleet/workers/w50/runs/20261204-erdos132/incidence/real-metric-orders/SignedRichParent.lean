import SignedBankLabels

open Finset
open scoped Classical BigOperators
namespace Erdos132.SignedRichParent
open SignedColorCapacity SignedParentCounts
variable {I D P : Type*}

/-- Localize the sum of *all* abundant colors, rather than choosing a
different rich parent separately for each color. For 2 or 3 bank colors
this gives the required parent with >2s or >3s cross edges. -/
theorem rich (S : Finset I) (group : I→P) (color : I→I→D) (C : Finset D)
    (nonempty : C.Nonempty) (sym : ∀x y,color x y=color y x)
    (locality : ∀x∈S,∀y∈S,x≠y→color x y∈C→group x=group y)
    (high : ∀d∈C,S.card<pairCount S color d) :
    ∃p∈S.image group,C.card*(cell S group p).card <
      ∑d∈C,pairCount (cell S group p) color d := by
  classical
  have summed : C.card*(S.card+1)≤∑d∈C,pairCount S color d := by
    have bound (d : D) (h : d∈C) : S.card+1≤pairCount S color d := high d h
    simpa using sum_le_sum bound
  have loc (d : D) (hd : d∈C) :
      pairCount S color d=∑p∈S.image group,pairCount (cell S group p) color d := by
    apply partition S group color d sym
    intro x mx y my ne co
    exact locality x mx y my ne (co.symm ▸ hd)
  have split : (∑d∈C,pairCount S color d)=
      ∑p∈S.image group,∑d∈C,pairCount (cell S group p) color d := by
    calc
      _ = ∑d∈C,∑p∈S.image group,pairCount (cell S group p) color d := sum_congr rfl loc
      _ = _ := sum_comm
  by_contra! cap
  have upper := sum_le_sum cap
  rw [←split,←Finset.mul_sum,←card_partition S group] at upper
  have positive : 0<C.card := card_pos.mpr nonempty
  rw [Nat.mul_add,Nat.mul_one] at summed
  omega

/-- Direct concrete Krull specialization at the third level. Interpreting
the summed multiplicity as the cross-edge count needs no disjointness
hypothesis beyond these labels being different Finset elements. -/
theorem physical {K G : Type*} [Field K] [LinearOrderedCommGroupWithZero G]
    (v : Valuation K G) (S : Finset K) (color : K→K→D) {e : K} (ne : e≠0)
    (δ : SignedKrullLevel.Residue v) (nz : δ≠0) (char : (3:SignedKrullLevel.Residue v)=0)
    (signed : ∀a∈S,∀b∈S,b≠a→∀x∈S,∀y∈S,y≠x→color x y=color a b→SignedKrullLevel.SignedRatio v (y-x) (b-a))
    (sym : ∀x y,color x y=color y x) (seen : (SignedBankLabels.labels v S color ne δ).Nonempty)
    (high : ∀d∈SignedBankLabels.labels v S color ne δ,S.card<pairCount S color d) :
    let C := SignedBankLabels.labels v S color ne δ
    let g := SignedValuationLevel.subparent (SignedKrullLevel.parent v e) (SignedKrullLevel.digit v e ne) δ
    ∃p∈S.image g,C.card*(cell S g p).card < ∑d∈C,pairCount (cell S g p) color d := by
  dsimp only
  apply rich S _ color _ seen sym _ high
  intro x mx y my diff eq
  exact SignedBankLabels.physical_locality v S color ne δ nz char signed mx my diff.symm (.inr eq)

end Erdos132.SignedRichParent
#print axioms Erdos132.SignedRichParent.rich
#print axioms Erdos132.SignedRichParent.physical
