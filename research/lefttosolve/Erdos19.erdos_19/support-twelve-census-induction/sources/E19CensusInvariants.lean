import E19TransportExtension
import E19LayerWitness

namespace E19CensusInvariants
open E19Unordered E19TransportExtension E19AutomaticExtension E19LayerWitness

abbrev sizeOfMask (m : Nat) := (points m).length

/-- On duplicate-free rows, a point isomorphism gives an actual permutation
of the rows after the same relabeling. Consequently it preserves the full
multiset of line sizes, including their multiplicities. -/
theorem size_multiset {left right : List Nat} (isom : Equivalent 12 left right)
    (dL : left.Nodup) (dR : right.Nodup) (bounded : ∀ m ∈ left, m < 2^12) :
    (left.map sizeOfMask).Perm (right.map sizeOfMask) := by
  obtain ⟨f,g,gf,fg,fix,forward,backward⟩ := isom
  have identity {m n : Nat} (b : m < 2^12) (pair : sameIncidence f m n) : move g m = n := by
    apply Nat.eq_of_testBit_eq
    intro y
    rw [move_bit gf fix b]
    simpa only [fg] using pair (g y)
  have movedND : (left.map (move g)).Nodup := by
    apply List.pairwise_map.mpr
    apply dL.imp_of_mem
    intro m n hm hn diff same
    apply diff
    apply Nat.eq_of_testBit_eq
    intro x
    have eq := congrArg (fun mask : Nat => mask.testBit (f x)) same
    simpa only [move_bit gf fix (bounded m hm),move_bit gf fix (bounded n hn),gf] using eq
  have reorder : (left.map (move g)).Perm right := by
    apply (List.perm_ext_iff_of_nodup movedND dR).mpr
    intro n
    constructor
    · intro h
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp h
      obtain ⟨r,hr,same⟩ := forward m hm
      rwa [identity (bounded m hm) same]
    · intro hn
      obtain ⟨m,hm,same⟩ := backward n hn
      exact List.mem_map.mpr ⟨m,hm,identity (bounded m hm) same⟩
  have out := reorder.map sizeOfMask
  rw [List.map_map] at out
  have equal : left.map (sizeOfMask ∘ move g) = left.map sizeOfMask :=
    List.map_inj_left.mpr (fun m hm => move_size gf fg fix (bounded m hm))
  rw [equal] at out
  exact out

theorem numerical_budgets {xs ys : List Nat}
    (same : (xs.map sizeOfMask).Perm (ys.map sizeOfMask)) :
    minimum xs = minimum ys ∧ loss xs = loss ys := by
  constructor
  · have eq := same.foldl_eq' (f := max) (fun a _ b _ z => by omega) 3
    simpa [minimum,List.foldl_map] using eq
  · let charge (n : Nat) := n * (n-1) / 2 - 1
    have eq := (same.map charge).sum_nat
    simpa [loss,List.map_map,Function.comp_def,charge] using eq

end E19CensusInvariants
#print axioms E19CensusInvariants.size_multiset
#print axioms E19CensusInvariants.numerical_budgets
