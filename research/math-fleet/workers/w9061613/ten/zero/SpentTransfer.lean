import ZeroTransfer
namespace PentominoSpent
open PentominoZeroEdge
open PentominoStateSet
open PentominoRowScan (successors)
open PentominoOrdinaryFrontier (farCandidates)

def representative (k : Nat) := if k<40 then k else 40+(k-40)%6
def cyclic (d p : Nat) := included (frontier d (576+p) 46) (frontier d (576+p) 40)

def pooled (d p low r : Nat) := collect (((List.range 46).filter (fun k=>decide (low≤k ∧ k%6=r))).flatMap
  (fun k=>keys (frontier d (576+p) k)))

theorem phase_reach {d p m : Nat} (period : cyclic d p=true) (L : Nat→Nat) (origin : L 0=0)
    (path : ∀ k<m,L (k+1)∈successors d (L k) (row d (576+p) k)) :
    has (frontier d (576+p) (representative m)) (L m)=true := by
  have go : ∀ k≤m,has (frontier d (576+p) (representative k)) (L k)=true := by
    intro k
    induction k with
    | zero => intro _; rw [origin]; exact collect_mem (by simp)
    | succ k ih =>
      intro bound
      have e : row d (576+p) k=row d (576+p) (representative k) := by
        by_cases early : k<40
        · simp [representative,early]
        · have a : ¬k<15 := by omega
          have b : ¬40+(k-40)%6<15 := by omega
          simp [row,representative,early,a,b]
      have move := path k (by omega)
      rw [e] at move
      have next := advance (ih (by omega)) move
      by_cases endPhase : 40≤k ∧ (k-40)%6=5
      · have x : representative k+1=46 := by unfold representative; split <;> omega
        have y : representative (k+1)=40 := by unfold representative; split <;> omega
        rw [x] at next
        rw [y]
        exact subsumed period next
      · have x : representative (k+1)=representative k+1 := by unfold representative; split <;> split <;> omega
        simpa only [x] using next
  exact go m (by omega)

theorem pool_reach {d p m low : Nat} (first : low≤m) (early : low≤40) (period : cyclic d p=true)
    (L : Nat→Nat) (origin : L 0=0)
    (path : ∀ k<m,L (k+1)∈successors d (L k) (row d (576+p) k)) :
    has (pooled d p low (m%6)) (L m)=true := by
  have hit := phase_reach period L origin path
  have low' : low≤representative m := by unfold representative; split <;> omega
  have bound : representative m<46 := by unfold representative; split <;> omega
  have phase : representative m%6=m%6 := by unfold representative; split <;> omega
  apply collect_mem
  apply List.mem_flatMap.mpr
  refine ⟨representative m,List.mem_filter.mpr ⟨List.mem_range.mpr bound,?_⟩,has_keys hit⟩
  simp [low',phase]

def mark (d y : Nat) := if y<d then 2^y else 0

def validate (d p q : Nat) (accept : Nat→Nat→Bool) := (List.range 6).all fun r=>
  let near := pooled d p 15 r
  let far := pooled d q 13 ((9-r)%6)
  (keys near).all fun u=>(List.range 15).all fun y=>accept r y ||
    (successors d u (mark d y)).all fun v=>(farCandidates d v).all fun w=>!(has far w)

theorem tag_of_walks {n x y d p q : Nat} (phase : n%6=0) (lo : 15≤x) (hi : x<n-15)
    (yb : y<15) (cycles : cyclic d p=true ∧ cyclic d q=true) (accept : Nat→Nat→Bool)
    (valid : validate d p q accept=true) (L R : Nat→Nat) (lz : L 0=0) (rz : R 0=0)
    (before : ∀ k<x,L (k+1)∈successors d (L k) (row d (576+p) k))
    (spend : L (x+1)∈successors d (L x) (mark d y))
    (back : ∀ k<n-x-3,R (k+1)∈successors d (R k) (row d (576+q) k))
    (join : R (n-x-3)∈farCandidates d (L (x+1))) : accept (x%6) y=true := by
  have near := pool_reach lo (by decide) cycles.1 L lz before
  have far := pool_reach (by omega : 13≤n-x-3) (by decide) cycles.2 R rz back
  have eq : (n-x-3)%6=(9-x%6)%6 := by omega
  rw [eq] at far
  have atPhase := List.all_eq_true.mp valid (x%6) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have atMark := List.all_eq_true.mp (List.all_eq_true.mp atPhase (L x) (has_keys near)) y (List.mem_range.mpr yb)
  rcases Bool.or_eq_true.mp atMark with accepted|excluded
  · exact accepted
  · have no := List.all_eq_true.mp (List.all_eq_true.mp excluded _ spend) _ join
    simp [far] at no

end PentominoSpent
#print axioms PentominoSpent.tag_of_walks
