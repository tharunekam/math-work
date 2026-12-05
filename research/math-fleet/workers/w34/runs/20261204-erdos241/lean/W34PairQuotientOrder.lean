import W34TwoLabelQuotient
import W34PrimeQuotient

/-! # A perfect two-label quotient of the prescribed size has power-of-two order -/

namespace W34PairQuotientOrder

open W34GroupSigned W34TwoLabelConstraint

variable {B C : Type*} [AddCommGroup B] [Fintype B] [DecidableEq B]
    [AddCommGroup C] [Fintype C] [DecidableEq C]

theorem power_of_two (x y : B → C) (hxy : ∀ i, x i≠y i)
    (hB3 : IsB3 (twoLabels x y)) (hS : signedSupport (twoLabels x y)=Finset.univ)
    (hd : Function.Bijective (fun i : B => i+i))
    (hM : (Fintype.card C:ℤ)=((twoLabels x y).card:ℤ)^2-((twoLabels x y).card:ℤ)+2) :
    ∃ n : ℕ, Fintype.card C=2^n := by
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (Fintype.card C) with h | ⟨p,hp,hpc,ho⟩
  · exact h
  · letI : Fact p.Prime := ⟨hp⟩
    obtain ⟨l,hl⟩ := W34PrimeQuotient.exists_surjective_zmod C p hpc
    have hz : (Fintype.card C:ZMod p)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpc
    have h2 : (2:ZMod p)≠0 := by
      intro he
      have hh : p∣2 := (ZMod.natCast_eq_zero_iff 2 p).mp he
      have hle := Nat.le_of_dvd (by decide : 0<2) hh
      have hge := hp.two_le
      obtain ⟨q,hq⟩ := ho
      omega
    have hc := congrArg (fun z : ℤ => (z:ZMod p)) hM
    push_cast at hc
    exact (W34TwoLabelQuotient.no_odd_prime_quotient p x y hxy hB3 hS l hl hd h2
      (hc.symm.trans hz)).elim

end W34PairQuotientOrder
