import Archive.Wiedijk100Theorems.FriendshipGraphs
import EndpointLeave
import SimpleEdgeCount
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
  let S := SimpleFour.asSimple G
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
  have same : Degree (SimpleFour.ofSimple S (LiteralFour.no_four G)) (p+1) := by
    simpa only [S,SimpleFour.ofSimple_asSimple] using reg
  have regular : S.IsRegularOfDegree (p+1) :=
    (SimpleEdgeCount.degree_iff S (LiteralFour.no_four G)).mp same
  exact friends.false_of_three_le_degree regular (by omega)

/-- The largest even regular degree remains p−1 at the final odd order. -/
theorem maximum_degree {n p : Nat} (prime : TruncatedOrders.Prime p) (odd : p%2=1)
    (nodd : n%2=1) (low : p*p≤n) (high : n≤p*p+p+1) :
    ExistsAt (p-1) n ∧ ∀ d, ExistsAt d n → d≤p-1 := by
  by_cases before : n≤p*p+p
  · exact ApexExtremal.maximum_degree prime odd nodd low before
  have last : n=p*p+p+1 := by omega
  have two := prime.1
  constructor
  · exact InfinityOrders.consecutive_orders prime odd (by omega) (by omega) (by omega)
      (by rwa [show p-1+1=p by omega]) high
  · rintro d ⟨G,reg⟩
    have parity := ApexExtremal.even_degree G reg nodd
    by_contra! too_large
    have next : p+1≤d := by omega
    have strict : p+1<d := by
      rcases eq_or_lt_of_le next with eq|lt
      · exact (exclude two last G (by simpa only [eq] using reg)).elim
      · exact lt
    have bound := HostDeletion.small_order G d (by omega) (HostDegrees.degree_fin G reg)
    have nint : (n:Int)=(p:Int)*p+p+1 := by exact_mod_cast last
    have positive : 0≤(p:Int) := by omega
    have grow := Int.mul_le_mul_of_nonneg_right (show (p:Int)+2≤d by omega) positive
    have more := Int.mul_le_mul_of_nonneg_left (show (p:Int)≤d-1 by omega)
      (show 0≤(d:Int) by omega)
    nlinarith

/-- Twice the maximum regular edge count at every odd order in the closed band. -/
theorem exact_directed {n p : Nat} (prime : TruncatedOrders.Prime p) (odd : p%2=1)
    (nodd : n%2=1) (low : p*p≤n) (high : n≤p*p+p+1) :
    TuranExtrema.rexDirected n=(n:Int)*(p-1 : Nat) :=
  (maximum_degree prime odd nodd low high).elim ApexExtremal.directed_of_maximum

#print axioms exclude
#print axioms maximum_degree
#print axioms exact_directed
end Ramsey552.EndpointFriendship
