import Singer707Ruler
import CyclicGapInterval

namespace W91.Singer707Interval

theorem prime_power_interval {q : ℕ} (hq : IsPrimePow q) (hlarge : 10000000 ≤ q) :
    q+1 ≤ Finset.maxSidonSubsetCard
      (Finset.Icc 1 ((q^2+q+1)-15001*(q^2+q+1)/(10000*(q+1)))) := by
  have hS : ∃ S : Finset (ZMod (q*q+q+1)), S.card=q+1 ∧ IsSidon (S : Set (ZMod (q*q+q+1))) := by
    simpa only [pow_two] using prime_power_modular_ruler hq
  obtain ⟨S,hc,hs⟩ := hS
  simpa only [pow_two] using W91.CyclicGapInterval.singer_large q hlarge S hc hs

end W91.Singer707Interval
