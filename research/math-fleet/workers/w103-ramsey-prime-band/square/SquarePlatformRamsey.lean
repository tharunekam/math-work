import SquarePlatformUpper

namespace Ramsey552.SquarePlatformRamsey
open SimpleGraph EdgePentagons SimpleFour CycleCopies RegularOrders RamseyColorings TuranComparison
open scoped BigOperators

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

#print axioms square
end Ramsey552.SquarePlatformRamsey
