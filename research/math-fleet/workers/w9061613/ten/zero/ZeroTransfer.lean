import StateSet
import ZeroCatalogue
import PairedWalks

namespace PentominoZeroEdge
open PentominoStateSet
open PentominoRowScan (successors)
open PentominoOrdinaryFrontier (farCandidates)

def frontier (d i : Nat) : Nat→Trie
  | 0 => collect [0]
  | k+1 => collect ((keys (frontier d i k)).flatMap (fun s=>successors d s (row d i k)))

def included (a b : Trie) := (keys a).all (has b)
def separated (d : Nat) (a b : Trie) :=
  (keys a).all fun s=>(farCandidates d s).all fun t=>!(has b t)

def record (d i j : Nat) :=
  let far := frontier d j 15
  let small := frontier d i 43
  let steady := frontier d i 73
  (included (frontier d i 79) steady && separated d small far) && separated d steady far

theorem subsumed {a b : Trie} {s : Nat} (ok : included a b=true) (arrived : has a s=true) :
    has b s=true := List.all_eq_true.mp ok s (has_keys arrived)

theorem disjoint {d s t : Nat} {a b : Trie} (ok : separated d a b=true)
    (near : has a s=true) (far : has b t=true) (join : t∈farCandidates d s) : False := by
  have edge := List.all_eq_true.mp (List.all_eq_true.mp ok s (has_keys near)) t join
  simp [far] at edge

theorem advance {d i s t k : Nat} (before : has (frontier d i k) s=true)
    (step : t∈successors d s (row d i k)) : has (frontier d i (k+1)) t=true := by
  exact collect_mem (List.mem_flatMap.mpr ⟨s,has_keys before,step⟩)

theorem finite_reach {d i m : Nat} (L : Nat→Nat) (origin : L 0=0)
    (path : ∀ k<m,L (k+1)∈successors d (L k) (row d i k)) : has (frontier d i m) (L m)=true := by
  have go : ∀ k≤m,has (frontier d i k) (L k)=true := by
    intro k
    induction k with
    | zero => intro _; rw [origin]; exact collect_mem (by simp)
    | succ k ih => intro h; exact advance (ih (by omega)) (path k (by omega))
  exact go m (by omega)

def representative (k : Nat) := if k<73 then k else 73+(k-73)%6

theorem periodic_reach {d i m : Nat} (cycle : included (frontier d i 79) (frontier d i 73)=true)
    (L : Nat→Nat) (origin : L 0=0) (path : ∀ k<m,L (k+1)∈successors d (L k) (row d i k)) :
    has (frontier d i (representative m)) (L m)=true := by
  have go : ∀ k≤m,has (frontier d i (representative k)) (L k)=true := by
    intro k
    induction k with
    | zero => intro _; rw [origin]; exact collect_mem (by simp)
    | succ k ih =>
      intro inside
      have e : row d i k=row d i (representative k) := by
        by_cases early : k<73
        · simp [representative,early]
        · have a : ¬k<15 := by omega
          have b : ¬73+(k-73)%6<15 := by omega
          simp [row,representative,early,a,b]
      have move := path k (by omega)
      rw [e] at move
      have next := advance (ih (by omega)) move
      by_cases endPhase : 73≤k ∧ (k-73)%6=5
      · have p : representative k+1=79 := by unfold representative; split <;> omega
        have q : representative (k+1)=73 := by unfold representative; split <;> omega
        rw [p] at next
        rw [q]
        exact subsumed cycle next
      · have p : representative (k+1)=representative k+1 := by unfold representative; split <;> split <;> omega
        simpa only [p] using next
  exact go m (by omega)

theorem eliminate_walks {n d a b : Nat} (size : n=60 ∨ (90≤n ∧ n%6=0)) (ok : record d a b=true)
    (L R : Nat→Nat) (lz : L 0=0) (rz : R 0=0)
    (left : ∀ k<n-17,L (k+1)∈successors d (L k) (row d a k))
    (right : ∀ k<15,R (k+1)∈successors d (R k) (row d b k))
    (join : R 15∈farCandidates d (L (n-17))) : False := by
  have checks : (included (frontier d a 79) (frontier d a 73)=true ∧
      separated d (frontier d a 43) (frontier d b 15)=true) ∧
      separated d (frontier d a 73) (frontier d b 15)=true := by
    simpa only [record,Bool.and_eq_true_iff] using ok
  have r := finite_reach R rz right
  have l := periodic_reach checks.1.1 L lz left
  rcases size with rfl|⟨large,phase⟩
  · exact disjoint checks.1.2 l r join
  · have eq : representative (n-17)=73 := by unfold representative; split <;> omega
    rw [eq] at l
    exact disjoint checks.2 l r join

end PentominoZeroEdge
#print axioms PentominoZeroEdge.eliminate_walks
