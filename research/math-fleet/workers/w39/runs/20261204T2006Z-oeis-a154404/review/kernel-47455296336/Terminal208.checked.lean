import ElementaryECPP
import ComputedTrace
import LucasBase
namespace W39ECPPTerminal
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem row208_scalar :
    Hex.ECPP.computedBits 672042693148404895903 0 238652532808486653298 26399286116587
      (.affine 184380041945763092625 651451928954649962892) 45 .infinity = some .infinity := by
  rfl

theorem row208_prime : Nat.Prime 672042693148404895903 := by
  apply W39ElementaryECPP.prime_of_reduced_torsion (q := 26399286116587)
    (by decide) prime26399286116587 (by
      have hs : Nat.sqrt 672042693148404895903 < 34359738368 := Nat.sqrt_lt'.2 (by decide)
      omega)
  intro p hpFact hp
  exact Hex.ECPP.reduced_torsion_of_computedBits
    (n := 672042693148404895903) (q := 26399286116587) (k := 45)
    (a := 0) (b := 238652532808486653298)
    (x := 184380041945763092625) (y := 651451928954649962892) (inv := 501940332038297884199)
    (by decide) (Or.inl (by decide)) (by decide) (by decide) (by decide)
    row208_scalar p hp

end W39ECPPTerminal

#print axioms W39ECPPTerminal.row208_scalar

#print axioms W39ECPPTerminal.row208_prime
