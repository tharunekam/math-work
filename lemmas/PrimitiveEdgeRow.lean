import lemmas.PrimitiveChannelNorm
import lemmas.PrimitiveChannelRows
import lemmas.PrimitiveTwoChannelCutoffs
import lemmas.PrimitiveNormCrt

/-! A single weighted CRT row for the fixed valuation witness of a channel
edge. Its modulus is the same prime power used by the truncation bound. -/

namespace PrimitiveSelector

private theorem channelCoordinates (seed : InertPrime) (start : InertPrimeEdge 3 seed.val)
    (c shift i : Nat) (hunit : (channelPrime seed (i+1)).Coprime (9*25^shift-4^c)) :
    ∃ a b : Int, (channelWeight seed start i : Int) ∣
      ((4^c : Nat) : Int) - ((25^shift : Nat) : Int)*(9+a^2+b^2) := by
  let e := channelEdge seed start i
  have odd : channelPrime seed (i+1)%2=1 := by have := e.modFour; omega
  have u25 := (Nat.coprime_mul_iff_right.mp e.units).2
  obtain ⟨a,b,h⟩ := channelNormCoordinates (k:=edgeLevel e) e.prime odd u25 hunit
  have div := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h.symm)
  refine ⟨a,b,?_⟩
  have cast25 : ((25 : Nat) : Int) = (25 : Int) := rfl
  have cast4 : ((4 : Nat) : Int) = (4 : Int) := rfl
  simpa only [channelWeight,Int.natCast_pow,cast25,cast4] using div

/-- The local pair chosen for this edge, at its fixed valuation modulus. -/
noncomputable def channelRow (seed : InertPrime) (start : InertPrimeEdge 3 seed.val)
    (c shift i : Nat) (hunit : (channelPrime seed (i+1)).Coprime (9*25^shift-4^c)) :
    WeightedNormRow :=
  let pair := channelCoordinates seed start c shift i hunit
  {modulus := channelWeight seed start i, weight := 25^shift, target := 4^c,
   a := Classical.choose pair, b := Classical.choose (Classical.choose_spec pair)}

theorem channelRow_valid (seed : InertPrime) (start : InertPrimeEdge 3 seed.val)
    (c shift i : Nat) (hunit : (channelPrime seed (i+1)).Coprime (9*25^shift-4^c)) :
    (channelRow seed start c shift i hunit).Valid :=
  Classical.choose_spec (Classical.choose_spec (channelCoordinates seed start c shift i hunit))

theorem channelRow_positive (seed : InertPrime) (start : InertPrimeEdge 3 seed.val)
    (c shift i : Nat) (hunit : (channelPrime seed (i+1)).Coprime (9*25^shift-4^c)) :
    0 < (channelRow seed start c shift i hunit).modulus :=
  Nat.pow_pos (by have := (channelEdge seed start i).prime.1; omega)

/-- A global solution of the row's congruence supplies precisely the local
implication used to force the next divisor of the shifted exponent. -/
theorem channelRow_step (seed : InertPrime) (start : InertPrimeEdge 3 seed.val)
    (c shift i : Nat) (hunit : (channelPrime seed (i+1)).Coprime (9*25^shift-4^c))
    (R : Nat) (global : (channelRow seed start c shift i hunit).weight*R %
      (channelRow seed start c shift i hunit).modulus =
      (channelRow seed start c shift i hunit).target % (channelRow seed start c shift i hunit).modulus) :
    ChannelStep (channelPrime seed i) (channelPrime seed (i+1)) R c shift := by
  let e := channelEdge seed start i
  have cert := fixed_edge_witness e
  exact ⟨Nat.lt_trans (by decide) (channelPrime_prime seed i).1, e.prime, e.modFour,
    e.units, edgeLevel e, edgeCofactor e, cert.1, cert.2.1, global⟩

#print axioms channelRow_valid
#print axioms channelRow_positive
#print axioms channelRow_step

end PrimitiveSelector
