module
prelude
public import UncappedHeavyMask
public import Init.Data.List.BasicAux
@[expose] public section
set_option maxHeartbeats 0
namespace Erdos132.UncappedHeavyCover
inductive Book where
  | empty
  | node (key : Nat) (value : Cylinder) (left right : Book)
def Book.lookup (k : Nat) : Book→Option Cylinder
  | .empty => none
  | .node j v l r => if k=j then some v else if k<j then Book.lookup k l else Book.lookup k r
def GoodKey (b : Book) (allowed : List Nat) (key : Nat) : Prop :=
  ∃ t, check (fun i=>b.lookup i) allowed (key/128) (initial (key/128) (key%128)) t=true
def GoodKeys (b : Book) (allowed : List Nat) : List Nat→Prop
  | [] => True
  | a::xs => GoodKey b allowed a ∧ GoodKeys b allowed xs

theorem GoodKeys.append {b : Book} {allowed xs ys : List Nat}
    (left : GoodKeys b allowed xs) (right : GoodKeys b allowed ys) :
    GoodKeys b allowed (xs++ys) := by
  induction xs with
  | nil => exact right
  | cons a xs ih => exact ⟨left.1,ih left.2⟩

theorem GoodKeys.member {b : Book} {allowed xs : List Nat} (ok : GoodKeys b allowed xs)
    {i : Nat} (present : i∈xs) : GoodKey b allowed i := by
  induction xs with
  | nil => cases present
  | cons a xs ih =>
    rcases List.mem_cons.mp present with e|later
    · cases e
      exact ok.1
    · exact ih ok.2 later

def coverHue (base keys : List Nat) (h : Nat) : Bool :=
  (List.range 128).all fun m=>decide (14≤base.count h+weight m → h*128+m∈keys)

theorem certified_heavy (b : Book) (allowed base keys : List Nat) (h : Nat)
    (small : h<5) (listed : coverHue base keys h=true) (ok : GoodKeys b allowed keys)
    (f : Nat→Fin 5) (heavy : 14≤base.count h+population f h)
    (forbidden : ∀ id r, b.lookup id=some r → ¬r.matches f) :
    ∃ raw∈allowed, Exact f raw := by
  apply register_heavy (fun i=>b.lookup i) allowed base f h small heavy _ forbidden
  intro m bound high
  have member:=(of_decide_eq_true (List.all_eq_true.mp listed m (List.mem_range.mpr bound))) high
  obtain ⟨t,green⟩:=GoodKeys.member ok member
  have one : (h*128+m)/128=h := by omega
  have two : (h*128+m)%128=m := by omega
  exact ⟨t,by simpa only [one,two] using green⟩
end Erdos132.UncappedHeavyCover
#print axioms Erdos132.UncappedHeavyCover.certified_heavy
end
