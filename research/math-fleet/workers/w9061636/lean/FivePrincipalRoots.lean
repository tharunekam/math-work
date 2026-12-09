import Mathlib.RingTheory.Henselian
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Tactic

open Polynomial
namespace BealCM.FiveFibre.FormalPicard

private def dividedPower {R : Type*} [CommRing R] (x y : R) : ℕ→R
  | 0 => 0
  | n+1 => x^n+y*dividedPower x y n

private theorem divided_difference {R : Type*} [CommRing R] (x y : R) (n : ℕ) :
    (x-y)*dividedPower x y n=x^n-y^n := by
  induction n with
  | zero => simp [dividedPower]
  | succ n ih =>
    rw [dividedPower,pow_succ,pow_succ]
    linear_combination y*ih

private theorem divided_residue {R S : Type*} [CommRing R] [CommRing S]
    (red : R→+*S) (x y : R) (hx : red x=1) (hy : red y=1) (n : ℕ) :
    red (dividedPower x y n)=(n:S) := by
  induction n with
  | zero => simp [dividedPower]
  | succ n ih => simp [dividedPower,hx,hy,ih,Nat.cast_succ,add_comm]

/-- In a Henselian pair, taking the n-th power is a bijection on the
multiplicative subgroup of elements congruent to one, whenever n is
invertible on the closed fibre. This allows zero divisors in section rings. -/
theorem principal_root {R : Type*} [CommRing R] (I : Ideal R) [HenselianRing R I]
    (n : ℕ) (hn : n≠0) (hN : IsUnit (n:R⧸I)) (a : R) (ha : Ideal.Quotient.mk I a=1) :
    ∃! x:R, Ideal.Quotient.mk I x=1 ∧ x^n=a := by
  let red := Ideal.Quotient.mk I
  let P : R[X] := X^n-C a
  have h₀ : P.eval 1∈I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simp [P,ha]
  have hu : IsUnit (red (P.derivative.eval 1)) := by
    simpa [red,P,derivative_X_pow] using hN
  obtain ⟨x,hx,hmem⟩ := HenselianRing.is_henselian (I:=I) P (monic_X_pow_sub_C a hn) 1 h₀ hu
  have xr : red x=1 := by
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    simpa [red,sub_eq_zero] using h
  have xp : x^n=a := by simpa [P,Polynomial.IsRoot.def,sub_eq_zero] using hx
  refine ⟨x,⟨xr,xp⟩,?_⟩
  intro y hy
  let d := dividedPower y x n
  have er : red d=(n:R⧸I) := divided_residue red y x hy.1 xr n
  haveI : IsLocalHom red := isLocalHom_of_le_jacobson (HenselianRing.jac (R:=R) (I:=I))
  have unit : IsUnit d := (isUnit_map_iff red d).mp (er.symm ▸ hN)
  obtain ⟨u,hu⟩ := unit
  have e : (y-x)*d=0 := by rw [show (y-x)*d=y^n-x^n from divided_difference _ _ _,hy.2,xp,sub_self]
  apply sub_eq_zero.mp
  calc y-x=((y-x)*(↑u:R))*(↑(u⁻¹):R) := by simp [mul_assoc]
       _=0 := by rw [hu,e,zero_mul]

theorem principal_power_injective {R : Type*} [CommRing R] (I : Ideal R) [HenselianRing R I]
    (n : ℕ) (hn : n≠0) (hN : IsUnit (n:R⧸I)) (x y : R)
    (hx : Ideal.Quotient.mk I x=1) (hy : Ideal.Quotient.mk I y=1) (hp : x^n=y^n) : x=y := by
  have h := principal_root I n hn hN (y^n) (by simp [hy])
  exact h.unique ⟨hx,hp⟩ ⟨hy,rfl⟩

#print axioms principal_root
#print axioms principal_power_injective
end BealCM.FiveFibre.FormalPicard
