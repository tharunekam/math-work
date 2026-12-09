import AmalgamationBatch
import RootedEmbedding
import CoverageInduction
import AllActualExclusions
import AllSixRootObstructions

namespace Erdos132.Amalgamation
open Erdos132.Coverage Erdos132.Coverage.Catalogue Erdos132.PatternRestriction

def Kept (n code : Nat) : Prop :=
  ∃ j : Id, sites j=n ∧ codes j=code ∧ kept j=true

def AllowedSpokes (n code : Nat) (accepted : List Nat) : Prop :=
  ∀ r : Fin n → Fin 4, Realizable (addRow (packed n code) r) →
    ∃ z∈accepted, ∀ k : Fin n, digit z k.val=r k

/-- Every physical squared-distance tableau ruled out by the finite
certificate has an independently proved planar impossibility theorem. -/
theorem denied (j : Id) (h : forbidden j=true) :
    ¬Realizable (packed (sites j) (codes j)) := by
  rcases Bool.or_eq_true_iff.mp h with marked|six
  · exact AlgebraicCatalogue.excluded_unrealizable j marked
  · obtain ⟨size,range⟩ := Bool.and_eq_true_iff.mp six
    have order : sites j=6 := by simpa using size
    have bounds : 524≤j.val ∧ j.val≤5358 := of_decide_eq_true range
    rw [order]
    exact SixForbidden.all_impossible j bounds.1 (by omega)

def Fits (b : Block) (r : Fin b.oldSize→Fin 4) (i : Fin b.parents.size) (c : Fin 4) : Prop :=
  ∀ j v : Fin b.oldSize, b.slots[j.val]! = v.val →
    (r v).val = if j.val+1=b.oldSize then c.val else b.back[(digit b.parents[i.val]! j.val).val]!

def Inputs (b : Block) (r : Fin b.oldSize→Fin 4) : Prop :=
  ∃ i : Fin b.parents.size, ∃ c : Fin 4, Fits b r i c

def Audited (b : Block) : Prop :=
  ∀ i : Fin b.parents.size, ∀ c : Fin 4,
    coordinateTest b i.val c.val=true ∧ check b i.val c.val=true

theorem coordinates_determine (b : Block) (layout : layoutTest b=true)
    (r : Fin b.oldSize → Fin 4) (i : Fin b.parents.size) (c : Fin 4)
    (coordinates : coordinateTest b i.val c.val=true) (fit : Fits b r i c) :
    (fun v : Fin b.oldSize => digit (row b i.val c.val) v.val)=r := by
  have covers := of_decide_eq_true layout
  have eqs := of_decide_eq_true coordinates
  funext v
  obtain ⟨j,eq⟩ := covers v
  apply Fin.ext
  have agreement := eqs j
  rw [eq] at agreement
  exact agreement.trans (fit j v eq).symm

theorem physical_output (b : Block) (layout : layoutTest b=true) (audited : Audited b)
    (r : Fin b.oldSize→Fin 4) (physical : Realizable (addRow (packed b.oldSize b.oldCode) r))
    (available : Inputs b r) :
    (b.anchorStep=true ∧ ∃ z∈b.allowed, ∀ k : Fin b.oldSize, digit z k.val=r k) ∨
      (b.anchorStep=false ∧ HasRepresentative Kept (addRow (packed b.oldSize b.oldCode) r)) := by
  obtain ⟨i,c,fit⟩ := available
  obtain ⟨coordinates,checked⟩ := audited i c
  have eq := coordinates_determine b layout r i c coordinates fit
  rcases recover b i.val c.val checked with ⟨mode,allowed⟩ | ⟨j,perm,w,cert⟩
  · exact Or.inl ⟨mode,_,allowed,fun k => congrFun eq k⟩
  · have e := rootedEmbedding cert
    rw [eq] at e
    by_cases bad : forbidden j=true
    · exact (denied j bad (restrict_realization e physical)).elim
    · have no : forbidden j=false := by cases v : forbidden j <;> simp_all
      have facts : b.anchorStep=false ∧ kept j=true ∧ sites j=b.oldSize+1 := by
        cases mode : b.anchorStep <;> cases keep : kept j <;> simp_all [permitted]
      exact Or.inr ⟨facts.1,codes j,⟨j,facts.2.2,rfl,facts.2.1⟩,
        reindex_site_count facts.2.2 e⟩

theorem anchor_output (b : Block) (anchor : b.anchorStep=true)
    (layout : layoutTest b=true) (audited : Audited b)
    (r : Fin b.oldSize→Fin 4) (physical : Realizable (addRow (packed b.oldSize b.oldCode) r))
    (available : Inputs b r) : ∃ z∈b.allowed, ∀ k : Fin b.oldSize, digit z k.val=r k := by
  rcases physical_output b layout audited r physical available with good|bad
  · exact good.2
  · simp [anchor] at bad

theorem terminal_output (b : Block) (terminal : b.anchorStep=false)
    (layout : layoutTest b=true) (audited : Audited b)
    (r : Fin b.oldSize→Fin 4) (physical : Realizable (addRow (packed b.oldSize b.oldCode) r))
    (available : Inputs b r) : HasRepresentative Kept (addRow (packed b.oldSize b.oldCode) r) := by
  rcases physical_output b layout audited r physical available with bad|good
  · simp [terminal] at bad
  · exact good.2

end Erdos132.Amalgamation
#print axioms Erdos132.Amalgamation.denied
#print axioms Erdos132.Amalgamation.coordinates_determine
#print axioms Erdos132.Amalgamation.physical_output
#print axioms Erdos132.Amalgamation.anchor_output
#print axioms Erdos132.Amalgamation.terminal_output
