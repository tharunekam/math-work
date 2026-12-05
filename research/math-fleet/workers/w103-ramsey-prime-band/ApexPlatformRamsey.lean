import ApexMinimum
import ApexRamsey
import ApexEndpointOrder
import PlatformRamsey
import SimpleEdgeCount
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! A two-value interval for the platform's quadrilateral-versus-star Ramsey number. -/
namespace Ramsey552.ApexPlatformRamsey
open SimpleGraph EdgePentagons SimpleFour CycleCopies RegularOrders RamseyColorings

theorem lower {m p : Nat} (hp : TruncatedOrders.Prime p) (odd : p%2=1)
    (low : p*p-p+1≤m) (high : m≤p*p+1) :
    m+p≤graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin m)) := by
  obtain ⟨g,reg,_⟩ := ApexRamsey.prime_band hp odd low high
  have ppos := hp.1
  rw [← PlatformRamsey.threshold_eq]
  have bound := RamseyThreshold.lower (m:=m) (k:=p-1)
    (fun n small => RamseyColorings.restrict (asSimple g) small (native_free g)
      (RamseyColorings.no_blue g reg))
  omega

theorem upper {m p : Nat} (below : m<p*p) :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin m))≤m+p+1 := by
  classical
  rw [← PlatformRamsey.threshold_eq]
  change sInf {N | RamseyThreshold.Forces m N} ≤ m+p+1
  apply Nat.sInf_le
  intro G
  by_cases red : (cycleGraph 4).IsContained G
  · exact Or.inl red
  right
  by_contra blue
  have high (v : Fin (m+p+1)) : p+1≤G.degree v := by
    have less : Gᶜ.degree v<m := by
      by_contra! contrary
      exact blue (RamseyThreshold.blue_of_degree Gᶜ v contrary)
    rw [SimpleGraph.degree_compl,Fintype.card_fin] at less
    have bound := G.degree_lt_card_verts v
    rw [Fintype.card_fin] at bound
    omega
  have total : (m+p+1)*(p+1)≤ ∑ v : Fin (m+p+1), G.degree v := by
    calc
      (m+p+1)*(p+1) = ∑ _v : Fin (m+p+1), (p+1) := by simp
      _ ≤ ∑ v : Fin (m+p+1), G.degree v := Finset.sum_le_sum (fun v _ => high v)
  rw [G.sum_degrees_eq_twice_card_edges] at total
  let free := literal_of_free G red
  apply ApexMinimum.forces_low_degree below (ofSimple G free)
  rw [SimpleEdgeCount.directed_eq_twice G free]
  exact_mod_cast total

/-- At each of p−1 consecutive star sizes, the Ramsey number has one of two
possible values. The endpoints use the exact formal-conjectures Ramsey definition. -/
theorem two_values {m p : Nat} (hp : TruncatedOrders.Prime p) (odd : p%2=1)
    (low : p*p-p+1≤m) (below : m<p*p) :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin m))=m+p ∨
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin m))=m+p+1 := by
  have bot := lower hp odd low (by omega)
  have top := upper below
  omega

/-- Zhang, Chen and Cheng's t=2 value for odd primes, proved by deleting the
class-zero apex and its affine absolute point. -/
theorem two_deletions {p : Nat} (hp : TruncatedOrders.Prime p) (odd : p%2=1) :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin (p*p-2)))=
      (p*p-2)+p+1 := by
  let m := p*p-2
  obtain ⟨g,avoid⟩ := ApexEndpointOrder.witness odd hp
  have noBlue : (RamseyColorings.Star m).Free (asSimple g)ᶜ := by
    rintro ⟨star⟩
    apply avoid
    refine ⟨star (Sum.inl 0),fun i=>star (Sum.inr i),?_,?_⟩
    · intro i j eq
      exact Sum.inr_injective (star.injective eq)
    · intro i
      exact star.toHom.map_adj (show (RamseyColorings.Star m).Adj (Sum.inl 0) (Sum.inr i) by
        simp [RamseyColorings.Star,completeBipartiteGraph])
  have bottom := RamseyThreshold.lower (m:=m) (k:=p)
    (fun n small=>RamseyColorings.restrict (asSimple g) small (native_free g) noBlue)
  rw [PlatformRamsey.threshold_eq] at bottom
  have pos := hp.1
  have sq := Nat.mul_pos (show 0<p by omega) (show 0<p by omega)
  have below : m<p*p := by dsimp [m];omega
  exact Nat.le_antisymm (upper below) bottom

#print axioms two_deletions
#print axioms lower
#print axioms upper
#print axioms two_values
end Ramsey552.ApexPlatformRamsey
