import SortedTripleMask

namespace Erdos41.SparseTripleSort

/-- Linear time certification on a sorted list. This allows large integer values
without allocating a bit at the value itself. -/
def increasing : List Nat → Bool
  | [] => true
  | [_] => true
  | a::b::xs => decide (a<b) && increasing (b::xs)

theorem ordered : ∀ l : List Nat, increasing l=true → l.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => by simp
  | a::b::xs, h => by
    obtain ⟨ab,tail⟩ := Bool.and_eq_true_iff.mp h
    have hlt : a<b := of_decide_eq_true ab
    have hp := ordered (b::xs) tail
    apply List.pairwise_cons.mpr
    refine ⟨?_,hp⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hm
    · exact hlt
    · exact Nat.lt_trans hlt ((List.pairwise_cons.mp hp).1 c hm)

def check (row : List Nat) : Bool :=
  increasing (((SortedTripleMask.triples row).map List.sum).mergeSort (fun a b => decide (a≤b)))

theorem sound (row : List Nat) (pass : check row=true) :
    PrefixTransplant.B3 (fun x => x∈row) := by
  let sums := (SortedTripleMask.triples row).map List.sum
  let cmp (a b : Nat) := decide (a≤b)
  have ord : (sums.mergeSort cmp).Pairwise (· < ·) := ordered _ pass
  have hd : (sums.mergeSort cmp).Nodup := ord.imp (fun h => Nat.ne_of_lt h)
  apply SortedTripleMask.b3_of_nodup row
  exact (List.mergeSort_perm sums cmp).nodup_iff.mp hd

#print axioms Erdos41.SparseTripleSort.sound

end Erdos41.SparseTripleSort
