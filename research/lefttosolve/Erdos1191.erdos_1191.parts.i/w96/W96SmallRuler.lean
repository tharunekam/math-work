import W96BitCertificate

/-! A kernel certificate for a concrete Sidon prefix and its rank bounds. -/

namespace W96SmallRuler

def marks : List ℕ := [0,1,3,7,12,20,30,44,65,80,96,122,147,181,203,251,289,360,400,474,564,592,661,774,821,915,969,1015,1158,1311,1394,1522,1571,1820,1895,2028,2253,2378,2509,2779,2924,3154,3353,3590,3796,3997,4296,4432,4778,4850,5122,5242,5297,5750,5997,6373,6800,6924,7459,7546,7788,8219,8502,8729,8941]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
/-- The first 65 marks of the coefficient-one witness form a Sidon set. -/
theorem sidon : IsSidon {a : ℕ | a ∈ marks} :=
  W96BitCertificate.isSidon_of_check marks (by decide +kernel)

/-- Each dyadic index through horizon six meets its coefficient-one bound. -/
theorem rank_caps : ∀ k : Fin 7,
    marks[2 ^ k.val]! ≤ (k.val + 1) * 4 ^ k.val := by decide +kernel

end W96SmallRuler
