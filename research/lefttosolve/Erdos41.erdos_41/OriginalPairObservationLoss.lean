module
prelude
public import FormalConjectures.ErdosProblems.«41»
public import UnfoldedMixedShellCharge
public import PairObservationLoss

@[expose] public section
namespace Erdos41.OriginalPairObservationLoss
open PairObservationLoss

/-- Count missed observations using only the deleted *values* of pair sums.
Extra values in the list need not be represented and repeated deletions are allowed. -/
theorem budget (A : Set Nat) (B : NtupleCondition A 3) (F deleted : List Nat)
    (old : ∀ a∈F,a∈A) (rows : List Record) (distinct : rows.Nodup)
    (lost : ∀ r∈rows,r.1∈F ∧ r.2.1∈F ∧ r.1<r.2.1 ∧ r.2.2∈A ∧
      (r.1+r.2.2∈deleted ∨ r.2.1+r.2.2∈deleted)) :
    rows.length≤deleted.length*(2*(F.length-1)) := by
  classical
  let represents (z : Nat) (s : Nat × Nat) := s.1∈A ∧ s.2∈A ∧ s.1+s.2=z
  let pick (z : Nat) := if h : ∃ s,represents z s then some h.choose else none
  let missing := deleted.filterMap pick
  have chosen (z : Nat) (hz : ∃ s,represents z s) :
      pick z = some hz.choose := by simp only [pick,dif_pos hz]
  have decoded {z : Nat} {s : Nat × Nat} (eq : pick z=some s) : represents z s := by
    by_cases hz : ∃ s,represents z s
    · rw [chosen z hz] at eq
      have same := Option.some.inj eq
      exact same ▸ hz.choose_spec
    · simp only [pick,dif_neg hz] at eq
      cases eq
  have represented : ∀ s∈missing,s.1∈A ∧ s.2∈A := by
    intro s hs
    obtain ⟨z,_,eq⟩ := List.mem_filterMap.mp hs
    have hit := decoded eq
    exact ⟨hit.1,hit.2.1⟩
  have endpoints {v x : Nat} (hv : v∈A) (hx : x∈A) (gone : v+x∈deleted) :
      ∃ s∈missing,v+x=s.1+s.2 := by
    have ok : ∃ s,represents (v+x) s := ⟨(v,x),hv,hx,rfl⟩
    exact ⟨ok.choose,List.mem_filterMap.mpr ⟨v+x,gone,chosen _ ok⟩,ok.choose_spec.2.2.symm⟩
  have h := PairObservationLoss.budget (UnfoldedMixedShellCharge.unique A B) F old missing
    represented rows distinct (by
      intro r hr
      rcases r with ⟨u,v,x⟩
      obtain ⟨hu,hv,ord,hx,one|two⟩ := lost _ hr
      · obtain ⟨s,hs,eq⟩ := endpoints (old _ hu) hx one
        exact ⟨hu,hv,ord,hx,s,hs,Or.inl eq⟩
      · obtain ⟨s,hs,eq⟩ := endpoints (old _ hv) hx two
        exact ⟨hu,hv,ord,hx,s,hs,Or.inr eq⟩)
  exact h.trans (Nat.mul_le_mul_right _ (List.length_filterMap_le pick deleted))

end Erdos41.OriginalPairObservationLoss
#print axioms Erdos41.OriginalPairObservationLoss.budget
