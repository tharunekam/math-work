import PhasePrimeRows211To241
import PhasePrimeRows251To281
import PhasePrimeRows283To313

namespace W91.PhaseArchive

set_option maxRecDepth 16000 in
theorem fifth_prime_range_211_313 (p : ℕ) (hlo : 211 ≤ p)
    (hhi : p ≤ 313) (hp : p.Prime) :
    p ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 ((p-1)^2-5)) := by
  have table : ∀ j : Fin 314, 211 ≤ j.val → j.val.Prime →
      j.val ∈ ({211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313} : Finset ℕ) := by decide
  have hm := table ⟨p,by omega⟩ hlo hp
  change p ∈ ({211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313} : Finset ℕ) at hm
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P211.interval
  · exact P223.interval
  · exact P227.interval
  · exact P229.interval
  · exact P233.interval
  · exact P239.interval
  · exact P241.interval
  · exact P251.interval
  · exact P257.interval
  · exact P263.interval
  · exact P269.interval
  · exact P271.interval
  · exact P277.interval
  · exact P281.interval
  · exact P283.interval
  · exact P293.interval
  · exact P307.interval
  · exact P311.interval
  · exact P313.interval

end W91.PhaseArchive
