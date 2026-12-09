import UncappedSevenReadout
import UncappedFrequencyBudget
import Mathlib.Data.List.Perm.Subperm

namespace Erdos132.SevenPinGeometry
open Erdos132.SixPinMeasurements
open Erdos132.UncappedFrequencyBudget (Counts total exhausted)
open OMA.S_erdos_132 (rareDistances)

/-- Only the ten edges incident to the last observer remain at this point. -/
def tenEdges (a b c : Fin 4) :=
  anchorEdges++spokes a++spokes b++spokes c++[chord a b,chord a c,chord b c]

set_option maxHeartbeats 0 in
theorem ten_forward : ∀a b c : Fin 4,[a,b,c].Nodup →
    (tenEdges a b c).length=45 ∧ (tenEdges a b c).Nodup ∧
      ∀ p∈tenEdges a b c,p.1<p.2 := by decide

def counts (xs : List Nat) : Counts := fun i=>xs.count i.val

theorem total_count (xs : List Nat) (bounded : ∀v∈xs,v<5) :
    total (counts xs)=xs.length := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    have rest:=ih (fun a h=>bounded a (List.mem_cons_of_mem _ h))
    have small:=bounded v (by simp)
    have casesV : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 := by omega
    rcases casesV with rfl|rfl|rfl|rfl|rfl <;>
      simp [total,counts,show (0 : Fin 5).val=0 from rfl,show (1 : Fin 5).val=1 from rfl,show (2 : Fin 5).val=2 from rfl,show (3 : Fin 5).val=3 from rfl,show (4 : Fin 5).val=4 from rfl] at rest ⊢ <;> omega

theorem total_chart {A} (q : Chart A) (es : List (Fin 11 × Fin 11)) :
    total (counts (q.hues es))=es.length := by
  rw [total_count (q.hues es)]
  · simp [Chart.hues]
  · intro x hx
    obtain ⟨e,_,rfl⟩:=List.mem_map.mp hx
    exact (q.label e.1 e.2).isLt

theorem rare_of_ten_budget {A} (q : Chart A) (size : A.card=11) (a b c : Fin 4)
    (separate : [a,b,c].Nodup)
    (debt : exhausted (counts (q.hues (tenEdges a b c))) 10=true) : 2≤(rareDistances A).card := by
  obtain ⟨len,unique,forward⟩:=ten_forward a b c separate
  have sub := unique.subperm (l₂:=allEdges) (fun e member=>covers_edges e.1 e.2 (forward e member))
  have included : (q.hues (tenEdges a b c)).Subperm (q.hues allEdges) := by
    obtain ⟨zs,perm,sublist⟩:=sub
    exact ⟨q.hues zs,perm.map _,sublist.map _⟩
  have bound (i : Fin 5) : counts (q.hues (tenEdges a b c)) i≤counts (q.hues allEdges) i :=
    List.subperm_iff_count.mp included i.val
  have balance : total (counts (q.hues (tenEdges a b c)))+10=total (counts (q.hues allEdges)) := by
    rw [total_chart,total_chart,len]
    rfl
  obtain ⟨x,y,ne,rx,ry⟩:=Erdos132.UncappedFrequencyBudget.two_rare _ _ 10 bound balance debt
  have full (i : Fin 5) : counts (q.hues allEdges) i=q.fullHues.count i := q.full_count_val i
  obtain ⟨px,fx⟩:=rx
  obtain ⟨py,fy⟩:=ry
  exact q.two_rare_of_counts size ne ((full x) ▸ px) ((full x) ▸ fx) ((full y) ▸ py) ((full y) ▸ fy)

end Erdos132.SevenPinGeometry
#print axioms Erdos132.SevenPinGeometry.total_count
#print axioms Erdos132.SevenPinGeometry.rare_of_ten_budget
