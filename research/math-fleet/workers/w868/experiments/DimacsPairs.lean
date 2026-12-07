prelude
import Init.Data.List.Nat.Range
import Init.Data.List.Lemmas
import Init.Data.Nat.MinMax
import Init.Omega
import Init.TacticsExtra

namespace W868.DimacsPairs

/-- Numerical variables for edges start at zero in `Std.Sat`, and the
generator visits the unordered pair (i,j) with i<j in lexicographic order. -/
def edgeNumber (n x y : Nat) : Nat :=
  let lo := min x y
  let hi := max x y
  lo * (2*n-lo-1) / 2 + (hi-lo-1)

def pairCount (n : Nat) : Nat := n*(n-1)/2

private def searchRow : Nat → Nat → Nat → Nat × Nat
  | 0, _, _ => (0,0)
  | w+1, x, k => if k < w then (x,x+1+k) else searchRow w (x+1) (k-w)

def endpoints (n k : Nat) : Nat × Nat := searchRow n 0 k

def allVariables (n : Nat) : List Nat := List.range (pairCount n)

def neighborVariables (n x : Nat) : List Nat :=
  ((List.range n).filter fun y => y != x).map (edgeNumber n x)

def Supported (n : Nat) : Prop := n=10 ∨ n=11 ∨ n=12 ∨ n=13

private def indexGood (n k : Nat) : Bool :=
  let (i,j) := endpoints n k
  decide (i<j ∧ j<n ∧ edgeNumber n i j = k)

private def pairGood (n i j : Nat) : Bool :=
  decide (i<j → edgeNumber n i j < pairCount n ∧ endpoints n (edgeNumber n i j) = (i,j))

private def checks (n : Nat) : Bool :=
  (allVariables n).all (indexGood n) &&
    (List.range n).all (fun i => (List.range n).all (pairGood n i))

set_option maxRecDepth 16000 in
private theorem checked10 : checks 10 = true := by rfl
set_option maxRecDepth 16000 in
private theorem checked11 : checks 11 = true := by rfl
set_option maxRecDepth 16000 in
private theorem checked12 : checks 12 = true := by rfl
set_option maxRecDepth 16000 in
private theorem checked13 : checks 13 = true := by rfl

private theorem checked {n : Nat} (w : Supported n) : checks n = true := by
  rcases w with rfl | rfl | rfl | rfl
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13

theorem from_index {n : Nat} (w : Supported n) {k : Nat} (hk : k ∈ allVariables n) :
    (endpoints n k).1 < (endpoints n k).2 ∧ (endpoints n k).2 < n ∧
      edgeNumber n (endpoints n k).1 (endpoints n k).2 = k := by
  have all := (Bool.and_eq_true_iff.mp (checked w)).1
  exact of_decide_eq_true ((List.all_eq_true.mp all) k hk)

theorem from_pair {n : Nat} (w : Supported n) {x y : Nat} (xy : x<y) (hy : y<n) :
    edgeNumber n x y ∈ allVariables n ∧ endpoints n (edgeNumber n x y) = (x,y) := by
  have all := (Bool.and_eq_true_iff.mp (checked w)).2
  have row := (List.all_eq_true.mp all) x (List.mem_range.mpr (by omega))
  have good := (List.all_eq_true.mp row) y (List.mem_range.mpr hy)
  have rule : x<y → edgeNumber n x y < pairCount n ∧ endpoints n (edgeNumber n x y) = (x,y) :=
    of_decide_eq_true good
  exact ⟨List.mem_range.mpr (rule xy).1,(rule xy).2⟩

theorem edgeNumber_comm (n x y : Nat) : edgeNumber n x y = edgeNumber n y x := by
  simp only [edgeNumber,Nat.min_comm x y,Nat.max_comm x y]

/-- The other endpoint extracted from an incident variable, including both
orientations used in a fixed vertex's degree counter. -/
def other (n x k : Nat) : Nat :=
  let (u,v) := endpoints n k
  if u=x then v else u

theorem incident_roundtrip {n : Nat} (w : Supported n) {x y : Nat} (hx : x<n) (hy : y<n)
    (ne : x ≠ y) : edgeNumber n x y ∈ allVariables n ∧ other n x (edgeNumber n x y) = y := by
  by_cases lt : x<y
  · obtain ⟨mem,pair⟩ := from_pair w lt hy
    exact ⟨mem,by simp [other,pair]⟩
  · have yx : y<x := by omega
    obtain ⟨mem,pair⟩ := from_pair w yx hx
    rw [edgeNumber_comm n x y]
    exact ⟨mem,by simp [other,pair,ne.symm]⟩

end W868.DimacsPairs

#print axioms W868.DimacsPairs.from_index
#print axioms W868.DimacsPairs.from_pair
#print axioms W868.DimacsPairs.incident_roundtrip
