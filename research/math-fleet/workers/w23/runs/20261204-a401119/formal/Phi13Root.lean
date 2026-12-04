import OMAStatements.S_oeis_a401119
import Mathlib

namespace MathFleet.W23.A401119

theorem exists_thirteenth_unity_in_twelve :
    ∃ ζ : GaloisField 2 12, ζ ≠ 1 ∧ ζ^13 = 1 := by
  let K := GaloisField 2 12
  obtain ⟨v,hv⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := Kˣ)).mp inferInstance
  have hcard : Nat.card K = 4096 := GaloisField.card 2 12 (by decide)
  have hv' : orderOf v = 4095 := by rw [hv,Nat.card_units,hcard]
  let u := v^(orderOf v / 13)
  have hu : orderOf u = 13 := by
    apply orderOf_pow_orderOf_div
    · rw [hv']
      decide
    · rw [hv']
      decide
  refine ⟨(u : K),?_,?_⟩
  · intro h
    have h1 : u=1 := Units.ext h
    rw [h1,orderOf_one] at hu
    omega
  · have h := pow_orderOf_eq_one u
    rw [hu] at h
    exact congrArg Units.val h

theorem phi13_root_relation {K : Type*} [Field K] [CharP K 2] {ζ : K}
    (hz : ζ ≠ 1) (hp : ζ^13 = 1) :
    ζ^12 = 1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11 := by
  let S := 1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11
  have h : (ζ-1)*(S+ζ^12)=0 := by
    calc
      _ = ζ^13-1 := by dsimp [S]; ring
      _ = 0 := sub_eq_zero.mpr hp
  have h0 : S+ζ^12=0 := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hz)
  exact (CharTwo.add_eq_zero.mp h0).symm

theorem exists_phi13_root :
    ∃ ζ : GaloisField 2 12, ζ^12 = 1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11 := by
  obtain ⟨ζ,hz,hp⟩ := exists_thirteenth_unity_in_twelve
  exact ⟨ζ,phi13_root_relation hz hp⟩

end MathFleet.W23.A401119
