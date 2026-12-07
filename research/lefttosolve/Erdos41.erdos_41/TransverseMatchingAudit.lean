module
prelude
public import SixTransverseTwentyFour

@[expose] public section
namespace Erdos41.SixTransverseTwentyFour
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

private theorem degree0 : row.all (fun x => decide ((neighbors 0 x).length=1)) = true := by decide +kernel
private theorem degree1 : row.all (fun x => decide ((neighbors 1 x).length=1)) = true := by decide +kernel
private theorem degree2 : row.all (fun x => decide ((neighbors 2 x).length=1)) = true := by decide +kernel
private theorem degree3 : row.all (fun x => decide ((neighbors 3 x).length=1)) = true := by decide +kernel
private theorem degree4 : row.all (fun x => decide ((neighbors 4 x).length=1)) = true := by decide +kernel
private theorem degree5 : row.all (fun x => decide ((neighbors 5 x).length=1)) = true := by decide +kernel

theorem degree_one (i : Fin 6) (x : Nat) (hx : x∈row) : (neighbors i x).length=1 := by
  have certified : row.all (fun v => decide ((neighbors i v).length=1))=true := by
    match i with
    | 0 => exact degree0
    | 1 => exact degree1
    | 2 => exact degree2
    | 3 => exact degree3
    | 4 => exact degree4
    | 5 => exact degree5
  exact of_decide_eq_true (List.all_eq_true.mp certified x hx)

theorem disjoint : ∀ (i j : Fin 6), i≠j →
    ((palette i).any (fun d => (palette j).contains d))=false := by decide +kernel

theorem thin : ∀ i : Fin 6, (residues i).length≤6 := by decide +kernel

end Erdos41.SixTransverseTwentyFour
#print axioms Erdos41.SixTransverseTwentyFour.degree_one
#print axioms Erdos41.SixTransverseTwentyFour.disjoint
#print axioms Erdos41.SixTransverseTwentyFour.thin
