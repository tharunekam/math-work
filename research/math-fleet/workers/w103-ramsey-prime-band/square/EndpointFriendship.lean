import EndpointFriendshipCore

namespace Ramsey552.EndpointFriendship
open EdgePentagons RegularOrders TuranComparison TuranExtrema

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

private theorem directed_of_maximum {n k : Nat} (witness : ExistsAt k n)
    (maximal : ∀ d, ExistsAt d n → d≤k) : rexDirected n=(n:Int)*k := by
  obtain ⟨H,Hreg⟩ := witness
  have lower := rex_dominates H Hreg
  rw [regular_count H Hreg] at lower
  have regular : IsRegular (regularExtremalGraph n) := by
    have some_regular : ∃ G : Graph (Fin n), IsRegular G := ⟨H,k,Hreg⟩
    exact (Classical.choose_spec (extremizer IsRegular some_regular)).1
  obtain ⟨d,reg⟩ := regular
  have cap := maximal d ⟨_,reg⟩
  have bound := Int.mul_le_mul_of_nonneg_left (show (d:Int)≤k by omega)
    (show 0≤(n:Int) by omega)
  apply Int.le_antisymm _ lower
  unfold rexDirected
  rw [regular_count _ reg]
  exact bound

/-- Twice the maximum regular edge count at every odd order in the closed band. -/
theorem exact_directed {n p : Nat} (prime : TruncatedOrders.Prime p) (odd : p%2=1)
    (nodd : n%2=1) (low : p*p≤n) (high : n≤p*p+p+1) :
    TuranExtrema.rexDirected n=(n:Int)*(p-1 : Nat) :=
  (maximum_degree prime odd nodd low high).elim directed_of_maximum

#print axioms maximum_degree
#print axioms exact_directed
end Ramsey552.EndpointFriendship
