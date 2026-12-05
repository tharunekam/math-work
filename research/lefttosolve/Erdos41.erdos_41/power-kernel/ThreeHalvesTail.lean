module
prelude
public import IndexedB3
public import PowerSmallWindow
public import PowerLargeWindow

@[expose] public section
namespace Erdos41.ThreeHalvesTail
open ThreeHalvesZero PowerSlots

/-- Integer parts of powers of 3/2 with the indicated starting exponent. -/
def tail (m x : Nat) : Prop := ∃ n, m≤n ∧ floorValue n=x

private theorem impossible (xs ys : List Nat) (ne : xs≠[]) (len : xs.length≤3)
    (bal : xs.length=ys.length) (left : ∀ e∈xs, 11≤e) (right : ∀ e∈ys, 11≤e)
    (dis : ∀ e∈xs, e∉ys) (eq : (xs.map floorValue).sum=(ys.map floorValue).sum) : False := by
  have hat : xs++ys≠[] := by simp [ne]
  let D := (xs++ys).max hat
  have hd : D∈xs++ys := List.max_mem hat
  have lx (a : Nat) (h : a∈xs) : a≤D := List.le_max_of_mem (List.mem_append_left ys h)
  have ly (a : Nat) (h : a∈ys) : a≤D := List.le_max_of_mem (List.mem_append_right xs h)
  by_cases low : D<38
  · exact PowerSmallWindow.excludes xs ys ne len bal
      (fun e h => ⟨left e h,Nat.lt_of_le_of_lt (lx e h) low⟩)
      (fun e h => ⟨right e h,Nat.lt_of_le_of_lt (ly e h) low⟩) dis eq
  have gl (a : Nat) (h : a∈xs) : 2≤floorValue a :=
    PowerSmallWindow.large a (by have := left a h; omega)
  have gr (a : Nat) (h : a∈ys) : 2≤floorValue a :=
    PowerSmallWindow.large a (by have := right a h; omega)
  rcases List.mem_append.mp hd with h|h
  · exact PowerLargeWindow.excludes D xs ys ⟨lx,ly,gl,gr,dis,len,bal,eq⟩ h (by omega)
  · exact PowerLargeWindow.excludes D ys xs
      ⟨ly,lx,gr,gl,fun a h₁ h₂ => dis a h₂ h₁,by omega,bal.symm,eq.symm⟩ h (by omega)

theorem b3_tail {m : Nat} (hm : 11≤m) : PrefixTransplant.B3 (tail m) := by
  apply IndexedB3.of_disjoint (fun n => m≤n) floorValue
  intro xs ys ne len bal left right dis p
  exact impossible xs ys ne len bal (fun e h => Nat.le_trans hm (left e h))
    (fun e h => Nat.le_trans hm (right e h)) dis p

private theorem counterexample {m : Nat} (hm : m≤10) : ¬PrefixTransplant.B3 (tail m) := by
  intro h
  have member (n : Nat) (hn : m≤n) : tail m (floorValue n) := ⟨n,hn,rfl⟩
  have first : PrefixTransplant.Supported (tail m) [floorValue 10,floorValue 13,floorValue 29] := by
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl <;> apply member <;> omega
  have second : PrefixTransplant.Supported (tail m) [floorValue 21,floorValue 26,floorValue 28] := by
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl <;> apply member <;> omega
  obtain ⟨l,r,distinct⟩ := ThreeHalvesFinite.preceding_collision
  exact distinct (h _ _ first second rfl rfl (by
    have l' : floorValue 10+floorValue 13+floorValue 29=128085 := l
    have r' : floorValue 21+floorValue 26+floorValue 28=128085 := r
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero]
    omega))

/-- The minimum starting exponent of an infinite B₃ tail is exactly eleven. -/
theorem b3_iff (m : Nat) : PrefixTransplant.B3 (tail m) ↔ 11≤m := by
  constructor
  · intro h
    by_cases l : m≤10
    · exact False.elim (counterexample l h)
    · omega
  · exact b3_tail

theorem unbounded (m B : Nat) : ∃ x, tail m x ∧ B≤x := by
  let start := max m 11
  have lower : 11≤start := Nat.le_max_right _ _
  have grows (t : Nat) : t≤floorValue (start+t) := by
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      have inc := PowerSmallWindow.increasing (start+t) (start+(t+1)) (by omega) (by omega)
      omega
  refine ⟨floorValue (start+B),⟨start+B,?_,rfl⟩,grows B⟩
  have hi : m≤start := Nat.le_max_left _ _
  omega

end Erdos41.ThreeHalvesTail
#print axioms Erdos41.ThreeHalvesTail.b3_iff
#print axioms Erdos41.ThreeHalvesTail.unbounded
