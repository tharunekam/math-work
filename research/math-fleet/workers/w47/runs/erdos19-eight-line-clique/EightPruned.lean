import EightMarkings
import Init.Data.Nat.Bitwise.Lemmas
import Init.Data.List.Count

namespace Erdos19.EightExtend

/-- Branch as soon as a new line would meet some older line twice, or would
use more than its permitted number of points. -/
def pruned (bit : Nat) : List Nat → Nat → Nat → List (List Nat)
  | [],_,_ => [[]]
  | x::xs,seen,room =>
    ((pruned bit xs seen room).map (x::·)) ++
    (if (x &&& seen)=0 ∧ 0<room then
      (pruned bit xs (seen ||| x) (room-1)).map ((x+bit)::·)
    else [])

/-- In a linear system any two points on the chosen new line have disjoint
old incident-line masks. This exact condition justifies pruning throughout
the extension, including the second extension across the seventh line. -/
theorem pruned_contains_observed {α : Type*} (points : List α) (signature : α → Nat)
    (bit : Nat) (on : α → Bool) (seen room : Nat)
    (small : points.countP on ≤ room)
    (prior : ∀ x∈points,on x=true → (signature x &&& seen)=0)
    (linear : points.Pairwise (fun x y => on x=true → on y=true →
      (signature x &&& signature y)=0)) :
    (points.map fun x => promote (signature x) bit (on x)) ∈
      pruned bit (points.map signature) seen room := by
  induction points generalizing seen room with
  | nil => simp [pruned]
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp linear
    cases hx : on x with
    | false =>
      have fewer : xs.countP on ≤ room := by simpa [List.countP_cons,hx] using small
      have choice := ih seen room fewer (fun y hy => prior y (by simp [hy])) tail
      simp only [List.map_cons,promote,hx,Bool.false_eq_true,if_false,pruned]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨_,choice,rfl⟩)
    | true =>
      have total : xs.countP on+1 ≤ room := by simpa [List.countP_cons,hx] using small
      have guard : (signature x &&& seen)=0 ∧ 0<room := ⟨prior x (by simp) hx,by omega⟩
      have fresh (y : α) (hy : y∈xs) (active : on y=true) :
          (signature y &&& (seen ||| signature x))=0 := by
        rw [Nat.and_or_distrib_left,prior y (by simp [hy]) active,
          Nat.and_comm (signature y) (signature x),head y hy hx active]
        decide
      have choice := ih (seen ||| signature x) (room-1) (by omega) fresh tail
      simp only [List.map_cons,promote,hx,if_true,pruned,guard]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,choice,rfl⟩)

#print axioms pruned_contains_observed
end Erdos19.EightExtend
