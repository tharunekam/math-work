import ApexOrders
import UnorderedCount
import TuranExtrema

/-! Exact regular extremal degrees at the odd orders in the interval from
an odd prime square through that square plus the prime. -/
namespace Ramsey552.ApexExtremal
open EdgePentagons RegularOrders TuranComparison TuranExtrema

/-- A regular graph on an odd number of vertices has even degree. -/
theorem even_degree {n d : Nat} (g : Graph (Fin n)) (reg : Degree g d) (odd : n%2=1) :
    d%2=0 := by
  have handshake := (regular_count g reg).symm.trans (UnorderedCount.directed_twice g)
  have rem := congrArg (fun a : Int => a%2) handshake
  change ((n:Int)*d)%2=(2*UnorderedCount.edges g)%2 at rem
  rw [Int.mul_emod (n:Int) d 2,show (n:Int)%2=1 by omega,Int.one_mul] at rem
  omega

/-- The upper bound needs only an odd parameter and the displayed upper
bound on the odd order. -/
theorem degree_upper {n p d : Nat} (podd : p%2=1) (nodd : n%2=1) (high : n≤p*p+p)
    (g : Graph (Fin n)) (reg : Degree g d) : d≤p-1 := by
  have even := even_degree g reg nodd
  have order := HostDeletion.small_order g d (by omega) (HostDegrees.degree_fin g reg)
  by_cases cap : d≤p-1
  · exact cap
  · have next : p+1≤d := by omega
    have gain := Int.mul_le_mul_of_nonneg_right (show (p:Int)+1≤d by omega)
      (show 0≤(p:Int) by omega)
    have rest := Int.mul_le_mul_of_nonneg_left (show (p:Int)≤d-1 by omega)
      (show 0≤(d:Int) by omega)
    have top : (n:Int)≤(p:Int)*p+p := by exact_mod_cast high
    rw [Int.add_mul,Int.one_mul] at gain
    omega

/-- On every odd order in the prime band the maximum attained regular degree
is precisely p−1. -/
theorem maximum_degree {n p : Nat} (prime : TruncatedOrders.Prime p) (podd : p%2=1)
    (nodd : n%2=1) (low : p*p≤n) (high : n≤p*p+p) :
    ExistsAt (p-1) n ∧ ∀ d, ExistsAt d n → d≤p-1 := by
  have positive := prime.1
  constructor
  · exact ApexOrders.consecutive_orders prime podd (by omega) (by omega) (by omega)
      (by rwa [show p-1+1=p by omega]) high
  · rintro d ⟨g,reg⟩
    exact degree_upper podd nodd high g reg

/-- An attained maximum regular degree determines twice the regular extremal
edge count. -/
theorem directed_of_maximum {n k : Nat} (witness : ExistsAt k n)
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

/-- The corresponding exact directed edge count equals twice the ordinary
regular extremal number. -/
theorem exact_directed {n p : Nat} (prime : TruncatedOrders.Prime p) (podd : p%2=1)
    (nodd : n%2=1) (low : p*p≤n) (high : n≤p*p+p) :
    rexDirected n=(n:Int)*(p-1 : Nat) :=
  (maximum_degree prime podd nodd low high).elim directed_of_maximum

#print axioms directed_of_maximum

#print axioms even_degree
#print axioms degree_upper
#print axioms maximum_degree
#print axioms exact_directed
end Ramsey552.ApexExtremal
