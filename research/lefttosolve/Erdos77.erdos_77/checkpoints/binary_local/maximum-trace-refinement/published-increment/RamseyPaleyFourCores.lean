prelude
import RamseyPaleyDuality

namespace Erdos77PaleyBase

private def rest (M : List Nat) : List Nat := (List.range 17).filter (fun x => !(M.contains x))

def cutRows (M : List Nat) : List (List Nat) :=
  (rest M).map (fun v => (List.range (edgePairs M).length).filter (fun i =>
    match (edgePairs M)[i]? with
    | some (a,b) => red v a == red a b && red v b == red a b
    | none => false))

def CoversRows (A : List (List Nat)) (d : Nat) (w : Nat → Nat) : Prop :=
  ∀ row : List Nat, row ∈ A → d ≤ (row.map w).sum

def cost6 (w : Nat → Nat) := ((List.range 6).map w).sum

private theorem closedRows (A : List (List Nat)) (d : Nat) (w : Nat → Nat)
    (h : A.all (fun r => decide (d≤(r.map w).sum))=true) : CoversRows A d w :=
  fun r hr => of_decide_eq_true (List.all_eq_true.mp h r hr)

theorem rows_first : cutRows [0,1,3,4] = [[0,2,3,5],[3,5],[1],[4],[2],[0],[1],[4],[5],[2],[1],[4],[0,3]] := by decide +kernel

theorem optimum_first :
    (∀ (d : Nat) (w : Nat → Nat), CoversRows (cutRows [0,1,3,4]) d w →
      5*d ≤ cost6 w) ∧
    (∃ w : Nat → Nat, CoversRows (cutRows [0,1,3,4]) 1 w ∧ cost6 w=5) := by
  constructor
  · intro d w h
    rw [rows_first] at h
    have h0 := h [0] (by decide +kernel)
    have h1 := h [1] (by decide +kernel)
    have h2 := h [2] (by decide +kernel)
    have h4 := h [4] (by decide +kernel)
    have h5 := h [5] (by decide +kernel)
    change 5*d ≤ w 0+(w 1+(w 2+(w 3+(w 4+(w 5+0)))))
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at h0 h1 h2 h4 h5 ⊢
    omega
  · refine ⟨(fun i => ([1,1,1,0,1,1] : List Nat)[i]?.getD 0),closedRows _ _ _ ?_,?_⟩ <;> decide +kernel

theorem rows_second : cutRows [0,1,4,5] = [[0,1],[4,5],[5],[3],[1],[0,4],[2],[2,3],[2],[1,5],[4],[3],[0]] := by decide +kernel

theorem optimum_second :
    (∀ (d : Nat) (w : Nat → Nat), CoversRows (cutRows [0,1,4,5]) d w →
      6*d ≤ cost6 w) ∧
    (∃ w : Nat → Nat, CoversRows (cutRows [0,1,4,5]) 1 w ∧ cost6 w=6) := by
  constructor
  · intro d w h
    rw [rows_second] at h
    have h0 := h [0] (by decide +kernel)
    have h1 := h [1] (by decide +kernel)
    have h2 := h [2] (by decide +kernel)
    have h3 := h [3] (by decide +kernel)
    have h4 := h [4] (by decide +kernel)
    have h5 := h [5] (by decide +kernel)
    change 6*d ≤ w 0+(w 1+(w 2+(w 3+(w 4+(w 5+0)))))
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at h0 h1 h2 h3 h4 h5 ⊢
    omega
  · refine ⟨(fun i => ([1,1,1,1,1,1] : List Nat)[i]?.getD 0),closedRows _ _ _ ?_,?_⟩ <;> decide +kernel


def numberOfTraces (M : List Nat) := ((rest M).map (fun v => mask v M)).eraseDups.length

def maximalTriangleCore (M : List Nat) : Bool :=
  (edgePairs M).all (fun e => M.all (fun x => x==e.1 || x==e.2 ||
    !(red e.1 x == red e.1 e.2 && red e.2 x == red e.1 e.2))) &&
  (cutRows M).all (fun row => !row.isEmpty)

theorem trace_counts_and_maximality :
    numberOfTraces [0,1,3,4]=10 ∧ numberOfTraces [0,1,4,5]=13 ∧ numberOfTraces core=12 ∧
    maximalTriangleCore [0,1,3,4]=true ∧ maximalTriangleCore [0,1,4,5]=true ∧
    maximalTriangleCore core=true := by decide +kernel

end Erdos77PaleyBase
#print axioms Erdos77PaleyBase.rows_first
#print axioms Erdos77PaleyBase.optimum_first
#print axioms Erdos77PaleyBase.rows_second
#print axioms Erdos77PaleyBase.optimum_second
#print axioms Erdos77PaleyBase.trace_counts_and_maximality
