import Archive.Wiedijk100Theorems.FriendshipGraphs
import EndpointLeave
import GraphOrderConstruction
import InfinityOrders
import ApexExtremal

/-! At equality in the two-path bound, every two distinct vertices have
exactly one common neighbor. The regular case of the friendship theorem
excludes every degree at least three. -/
namespace Ramsey552.EndpointFriendship
open EdgePentagons RegularOrders

theorem exclude {p n : Nat} (large : 2≤p) (size : n=p*p+p+1)
    (G : Graph (Fin n)) (reg : Degree G (p+1)) : False := by
  classical
  let S := GraphOrderConstruction.toSimple G
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have friends : Theorems100.Friendship S := by
    intro v w distinct
    have common : ∃ x, G.adj v x ∧ G.adj w x := by
      by_contra none
      have miss : LeaveMatrix.Leave G v w := ⟨distinct,none⟩
      have zero := EndpointLeave.no_leave size G reg v w
      simp [LeaveMatrix.entry,miss] at zero
    obtain ⟨a,va,wa⟩ := common
    refine Fintype.card_eq_one_iff.mpr ⟨⟨a,va,wa⟩,?_⟩
    intro b
    apply Subtype.ext
    exact G.unique distinct b.property.1 b.property.2 va wa
  have regular : S.IsRegularOfDegree (p+1) :=
    fun v => GraphOrderConstruction.degree G reg v
  exact friends.false_of_three_le_degree regular (by omega)

#print axioms exclude
end Ramsey552.EndpointFriendship
