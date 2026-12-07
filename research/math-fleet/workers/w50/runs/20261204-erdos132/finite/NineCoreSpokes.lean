module
prelude
public import Init.Data.Array.Lemmas
public import Init.Data.List.Lemmas
public import Init.Data.Fin.Lemmas
public import Init.Data.Bool
public import Init.Data.Prod
public import Init.RCases
public import Init.Omega
public import Init.ByCases
public import Init.Data.List.Count
public section
namespace Erdos132.NineCoreSpokes

@[expose] def root5521 : List Nat := [0,0,1,2,0,2,3,1,0,0,1,2,3,1,2,2,0,1,1,2,3,3,3,2,2,1,3,2,1,2,1,2,2,2,2,2]
@[expose] def stars5521 : List (List Nat) := [
  [1,3,4,4,2,0,3,0,1],
  [1,4,4,4,2,0,3,0,1],
  [2,4,3,2,1,0,2,1,3],
  [3,2,4,0,2,1,1,3,2],
  [3,4,1,2,0,4,1,3,0],
  [4,1,3,0,4,2,0,1,3],
  [4,1,4,0,4,2,0,1,3],
  [4,3,2,1,0,2,3,2,1],
  [4,4,1,2,0,4,1,3,0]]

theorem small5521 (w : List Nat) (listed : w ∈ stars5521) : w.count 0 ≤ 2 := by
  have ok : stars5521.all (fun v => decide (v.count 0 ≤ 2)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp ok w listed)

theorem short5521 (a b : List Nat) (link : Nat) (ha : a ∈ stars5521) (hb : b ∈ stars5521) :
    (root5521 ++ a ++ b ++ [link]).count 0 ≤ 11 := by
  have x := small5521 a ha
  have y := small5521 b hb
  have r : root5521.count 0 = 6 := by decide
  rw [List.count_append,List.count_append,List.count_append,r]
  by_cases eq : link=0
  · subst link
    simp only [List.count_cons_self,List.count_nil]
    omega
  · have empty : [link].count 0=0 := by simp [eq]
    rw [empty]
    omega

@[expose] def root5524 : List Nat := [0,1,2,1,3,2,3,0,2,1,1,2,3,3,0,0,3,2,3,0,3,3,3,2,0,3,0,0,2,3,0,3,3,3,3,3]
@[expose] def stars5524 : List (List Nat) := [
  [0,4,1,3,2,3,1,2,0],
  [1,3,0,4,1,1,3,0,2],
  [1,4,1,3,0,0,4,1,2],
  [3,1,4,0,1,3,1,0,2],
  [3,3,1,1,4,0,0,3,2],
  [4,0,3,1,2,1,3,2,0],
  [4,1,3,1,0,4,0,1,2],
  [4,4,2,3,3,2,1,1,0],
  [4,4,3,2,3,1,2,1,0]]

theorem small5524 (w : List Nat) (listed : w ∈ stars5524) : w.count 1 ≤ 3 := by
  have ok : stars5524.all (fun v => decide (v.count 1 ≤ 3)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp ok w listed)

theorem short5524 (a b : List Nat) (link : Nat) (ha : a ∈ stars5524) (hb : b ∈ stars5524) :
    (root5524 ++ a ++ b ++ [link]).count 1 ≤ 11 := by
  have x := small5524 a ha
  have y := small5524 b hb
  have r : root5524.count 1 = 4 := by decide
  rw [List.count_append,List.count_append,List.count_append,r]
  by_cases eq : link=1
  · subst link
    simp only [List.count_cons_self,List.count_nil]
    omega
  · have empty : [link].count 1=0 := by simp [eq]
    rw [empty]
    omega

end Erdos132.NineCoreSpokes
#print axioms Erdos132.NineCoreSpokes.short5521
#print axioms Erdos132.NineCoreSpokes.short5524
