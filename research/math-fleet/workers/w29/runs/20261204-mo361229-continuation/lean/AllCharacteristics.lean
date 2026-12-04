import GenericSmoothOpen
import GoodFibers
import SmoothOpenFibers

namespace ProfiniteDomain.Reducedness

open OMA.S_mo_361229

/-- Under the hypotheses of the registered domain-transfer problem, the second
ring is reduced in every characteristic. -/
theorem reduced_of_exact_completion_equiv {R S : Type} [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] [IsDomain R]
    (e : profCompl R ≃+* profCompl S) : IsReduced S := by
  rcases CharP.exists' R with hchar | ⟨p, hprime, hchar⟩
  · letI : CharZero R := hchar
    obtain ⟨h, h0, hs⟩ := ProfiniteDomain.GenericSmoothOpen.exists_nonzero_smooth_open R
    letI : Algebra.Smooth ℤ (Localization.Away h) := hs
    obtain ⟨N, hN, hgood⟩ := good_fibers_of_smooth_principal_open R h h0
    exact reduced_of_source_good_fibers e N hN hgood
  · letI : Fact p.Prime := hprime
    letI : CharP R p := hchar
    exact reduced_of_completion_equiv_charP p e

end ProfiniteDomain.Reducedness
