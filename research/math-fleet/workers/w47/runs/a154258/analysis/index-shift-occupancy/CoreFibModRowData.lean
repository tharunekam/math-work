module

prelude
public import CoreFibModCollisions
public import Init.Data.List.Range
import Init.RCases

@[expose] public section
set_option autoImplicit false
namespace A154258.ResidueCertificate.Core.FibModPeriod

inductive RowKind where | all | unit | zeroColumn

def restriction (u : RowKind) (s : Nat) : Prop :=
  match u with
  | .all => True
  | .unit => s%3≠0
  | .zeroColumn => s%3≠0 ∧ s≠4 ∧ s≠5

def firstRows (k : Nat) : RowKind → List Nat
  | .all => [1,3,4,5,6*k+4]
  | .unit => [1,4,5,6*k+4]
  | .zeroColumn => [1,6*k+4]

def laterRows (k j : Nat) : RowKind → List Nat
  | .all => [6*j,6*j+1,6*j+2,6*j+3,6*j+4,6*j+5,
    6*k+6*j,6*k+6*j+2,6*k+6*j+4]
  | .unit | .zeroColumn => [6*j+1,6*j+2,6*j+4,6*j+5,6*k+6*j+2,6*k+6*j+4]

noncomputable def rows (k : Nat) (u : RowKind) : List Nat :=
  firstRows k u ++ (List.range (k-1)).flatMap (fun j=>laterRows k (j+1) u)

theorem flat_length {α β : Type} (l : List α) (f : α→List β) (d : Nat)
    (b : ∀ x, (f x).length=d) : (l.flatMap f).length=l.length*d := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,b,ih,Nat.succ_mul]
    omega

theorem rows_length (k : Nat) (hk : 0<k) (u : RowKind) :
    (rows k u).length = match u with
      | .all => 9*k-4 | .unit => 6*k-2 | .zeroColumn => 6*k-4 := by
  cases u
  · unfold rows
    rw [List.length_append,flat_length _ _ 9 (by intro j;rfl),List.length_range]
    change 5+(k-1)*9=9*k-4
    omega
  · unfold rows
    rw [List.length_append,flat_length _ _ 6 (by intro j;rfl),List.length_range]
    change 4+(k-1)*6=6*k-2
    omega
  · unfold rows
    rw [List.length_append,flat_length _ _ 6 (by intro j;rfl),List.length_range]
    change 2+(k-1)*6=6*k-4
    omega

noncomputable def nonzeroCols (k : Nat) : List Nat :=
  [1] ++ (List.range (k-1)).flatMap (fun j=>[3*(j+1)+1,3*(j+1)+2])

theorem col_mem (k t : Nat) (c : Col k t) (nd : t%3≠0) : t∈nonzeroCols k := by
  obtain ⟨le,n2⟩:=c
  cases Nat.decEq t 1 with
  | isTrue h => subst t;exact List.mem_append_left _ (List.Mem.head _)
  | isFalse h =>
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨t/3-1,List.mem_range.mpr (by omega),?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]; omega

theorem cols_length (k : Nat) (hk : 0<k) : (nonzeroCols k).length=2*k-1 := by
  unfold nonzeroCols
  rw [List.length_append,flat_length _ _ 2 (by intro j;rfl),List.length_range]
  change 1+(k-1)*2=2*k-1
  omega

#print axioms rows_length
#print axioms col_mem
end A154258.ResidueCertificate.Core.FibModPeriod
