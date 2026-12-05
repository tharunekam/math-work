import Orientation15
import Mask15

namespace Green17Orientation15

theorem original_blocks (f : Nat → Bool)
    (original : ∀ a d : Nat, 0<d → a+16*d<278 → ∃ j : Nat, j<17 ∧ f (a+j*d)=true) :
    ∃ q∈blocks, ∀ i∈q.2, if q.1 then Green17Signature15.hit (fun k => f (2*k+1)) 1 i=true
      else Green17Signature15.hit (fun k => f (2*k)) 0 i=true := by
  obtain ⟨⟨side,indices⟩,member,satisfies⟩ :=
    covering (fun i => Green17Signature15.hit (fun k => f (2*k)) 0 i=true)
  refine ⟨(side,indices),member,?_⟩
  intro i hi
  have bit := satisfies i hi
  cases side with
  | false => exact bit
  | true =>
    change ¬ Green17Signature15.hit (fun k => f (2*k)) 0 i=true at bit
    exact (Green17Signature15.partitions f original i).resolve_left bit

#print axioms original_blocks
end Green17Orientation15
