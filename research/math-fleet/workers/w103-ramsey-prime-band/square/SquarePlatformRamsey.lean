import SquareRamseyWitness
import ApexPlatformRamsey
import EndpointFriendship

/-! Parsons's exact square Ramsey number, in the prime case, for the platform definition. -/
namespace Ramsey552.SquarePlatformRamsey
open SimpleGraph EdgePentagons SimpleFour CycleCopies RegularOrders RamseyColorings TuranComparison
open scoped BigOperators

/-- If there is no red quadrilateral at projective order, the complementary graph
contains a star with p² leaves. Equality in the degree bound would force a regular
friendship graph of degree at least three. -/
theorem upper {p : Nat} (two : 2≤p) :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin (p*p)))≤p*p+p+1 := by
  classical
  rw [←PlatformRamsey.threshold_eq]
  change sInf {N | RamseyThreshold.Forces (p*p) N}≤p*p+p+1
  apply Nat.sInf_le
  intro G
  by_cases red : (cycleGraph 4).IsContained G
  · exact Or.inl red
  right
  by_contra blue
  have high (v : Fin (p*p+p+1)) : p+1≤G.degree v := by
    have less : Gᶜ.degree v<p*p := by
      by_contra! h
      exact blue (RamseyThreshold.blue_of_degree Gᶜ v h)
    rw [SimpleGraph.degree_compl,Fintype.card_fin] at less
    have bound := G.degree_lt_card_verts v
    rw [Fintype.card_fin] at bound
    omega
  let free := literal_of_free G red
  let H := ofSimple G free
  have total : HostDeletion.sumF (fun v => (G.degree v:Int))=directed H := by
    rw [SimpleEdgeCount.sumF_mathlib,SimpleEdgeCount.directed_eq_twice G free]
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have size : ∀ v, G.degree v=p+1 := by
    intro v
    have forced := SquareRamseyWitness.constant_at_equality (fun w=>(G.degree w:Int)) ((p:Int)+1)
      (fun w=>by exact_mod_cast high w) (by rw [total];exact SquareRamseyWitness.upper_at rfl H) v
    exact_mod_cast forced
  exact EndpointFriendship.exclude two rfl H ((SimpleEdgeCount.degree_iff G free).mpr size)

/-- The prime case of the classical formula R(C4,K(1,p²))=p²+p+1. -/
theorem square {p : Nat} (prime : TruncatedOrders.Prime p) :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin (p*p)))=p*p+p+1 := by
  obtain ⟨g,avoid⟩ := SquareRamseyWitness.witness prime
  have noBlue : (RamseyColorings.Star (p*p)).Free (asSimple g)ᶜ := by
    rintro ⟨star⟩
    apply avoid
    refine ⟨star (Sum.inl 0),fun i=>star (Sum.inr i),?_,?_⟩
    · intro i j eq
      exact Sum.inr_injective (star.injective eq)
    · intro i
      exact star.toHom.map_adj (show (RamseyColorings.Star (p*p)).Adj (Sum.inl 0) (Sum.inr i) by
        simp [RamseyColorings.Star,completeBipartiteGraph])
  have lower := RamseyThreshold.lower (m:=p*p) (k:=p)
    (fun n small=>RamseyColorings.restrict (asSimple g) small (native_free g) noBlue)
  rw [PlatformRamsey.threshold_eq] at lower
  exact Nat.le_antisymm (upper prime.1) lower

/-- Parsons's universal upper bound, using the integer square root. -/
theorem parsons {m : Nat} (large : 2≤m) :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin m))≤m+(m-1).sqrt+2 :=
  SquareRamseyWitness.universal_from_squares
    (fun n => graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin n)))
    (fun h => ApexPlatformRamsey.upper h) (fun h => upper h) large

#print axioms parsons
#print axioms upper
#print axioms square
end Ramsey552.SquarePlatformRamsey
