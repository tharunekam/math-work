import FiveBinaryFreyChart
import FreyBranchQuintic
import Mathlib.RingTheory.AdjoinRoot

open Polynomial
namespace BealCM.FiveFibre
namespace IntegralTower
noncomputable section

/-- Integral radical algebra, with the generators and its universal map. -/
abbrev radicalPoly {R : Type*} [CommRing R] (n : ℕ) (a : R) : R[X] := X^n-C a
abbrev Radical {R : Type*} [CommRing R] (n : ℕ) (a : R) := AdjoinRoot (radicalPoly n a)
abbrev inclusion {R : Type*} [CommRing R] (n : ℕ) (a : R) := AdjoinRoot.of (radicalPoly n a)
abbrev generator {R : Type*} [CommRing R] (n : ℕ) (a : R) := AdjoinRoot.root (radicalPoly n a)

@[simp] theorem generator_pow {R : Type*} [CommRing R] (n : ℕ) (a : R) :
    (generator n a)^n=inclusion n a a := by
  have hh := AdjoinRoot.mk_self (f := radicalPoly n a)
  simpa [radicalPoly,generator,inclusion,sub_eq_zero] using hh

def radicalMap {R S : Type*} [CommRing R] [CommRing S] (n : ℕ) (a : R)
    (f : R→+*S) (u : S) (hu : u^n=f a) : Radical n a→+*S :=
  AdjoinRoot.lift f u (by simp [radicalPoly,hu])

@[simp] theorem radicalMap_inclusion {R S : Type*} [CommRing R] [CommRing S] (n : ℕ) (a : R)
    (f : R→+*S) (u : S) (hu : u^n=f a) (x : R) :
    radicalMap n a f u hu (inclusion n a x)=f x := AdjoinRoot.lift_of _

@[simp] theorem radicalMap_generator {R S : Type*} [CommRing R] [CommRing S] (n : ℕ) (a : R)
    (f : R→+*S) (u : S) (hu : u^n=f a) :
    radicalMap n a f u hu (generator n a)=u := AdjoinRoot.lift_root _

theorem radical_ext {R S : Type*} [CommRing R] [CommRing S] {n : ℕ} {a : R}
    {f g : Radical n a→+*S} (base : ∀v, f (inclusion n a v)=g (inclusion n a v))
    (root : f (generator n a)=g (generator n a)) : f=g :=
  AdjoinRoot.ringHom_ext (RingHom.ext base) root

variable (R : Type*) [CommRing R]
abbrev fifthCycloPoly : R[X] := X^4+X^3+X^2+X+1
abbrev Cyclo := AdjoinRoot (fifthCycloPoly R)
abbrev baseMap : R→+*Cyclo R := AdjoinRoot.of _
abbrev zeta : Cyclo R := AdjoinRoot.root _

theorem zeta_sum : (zeta R)^4+(zeta R)^3+(zeta R)^2+zeta R+1=0 := by
  simpa [fifthCycloPoly,zeta] using AdjoinRoot.mk_self (f := fifthCycloPoly R)
@[simp] theorem zeta_fifth : (zeta R)^5=1 := by linear_combination (zeta R-1)*(zeta_sum R)

private theorem inverse_sum {A : Type*} [CommRing A] (z : A) (he : z^4+z^3+z^2+z+1=0)
    (h : z^5=1) : (z^4)^4+(z^4)^3+(z^4)^2+z^4+1=0 := by
  have p16 : (z^4)^4=z := by calc (z^4)^4=(z^5)^3*z := by ring
                                    _=z := by rw [h]; ring
  have p12 : (z^4)^3=z^2 := by calc (z^4)^3=(z^5)^2*z^2 := by ring
                                      _=z^2 := by rw [h]; ring
  have p8 : (z^4)^2=z^3 := by calc (z^4)^2=z^5*z^3 := by ring
                                     _=z^3 := by rw [h]; ring
  rw [p16,p12,p8]
  linear_combination he

def conjugation : Cyclo R→+*Cyclo R :=
  AdjoinRoot.lift (baseMap R) ((zeta R)^4)
    (by simpa [fifthCycloPoly] using inverse_sum (zeta R) (zeta_sum R) (zeta_fifth R))
@[simp] theorem conjugation_base (a : R) : conjugation R (baseMap R a)=baseMap R a :=
  AdjoinRoot.lift_of _
@[simp] theorem conjugation_zeta : conjugation R (zeta R)=(zeta R)^4 := AdjoinRoot.lift_root _

theorem conjugation_twice (v : Cyclo R) : conjugation R (conjugation R v)=v := by
  have e : (conjugation R).comp (conjugation R)=RingHom.id _ := by
    apply AdjoinRoot.ringHom_ext
    · ext a : 1
      simp [baseMap,conjugation]
    · change conjugation R (conjugation R (zeta R))=zeta R
      simp only [conjugation_zeta,map_pow]
      calc ((zeta R)^4)^4=((zeta R)^5)^3*zeta R := by ring
           _=zeta R := by simp
  exact DFunLike.congr_fun e v

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
/-- A fixed square root of -1 exists in the base ring Z₅, hence is fixed
by every endomorphism over Z₅ of the integral tower. -/
theorem base_sqrt_neg_one : ∃i:ℤ_[5],i^2= -1 ∧ (5:ℤ_[5])∣i-2 := by
  have h4 : IsUnit (4:ℤ_[5]) := by
    by_contra h
    have hd := (PadicInt.norm_lt_one_iff_dvd (4:ℤ_[5])).mp (PadicInt.not_isUnit_iff.mp h)
    have ht := (PadicInt.pow_p_dvd_int_iff (p:=5) 1 (4:ℤ)).mp (by simpa using hd)
    norm_num at ht
  obtain ⟨u,hu⟩ := h4
  obtain ⟨s,hs⟩ := BealCM.root_of_linear_reduction (5:ℤ_[5]) 1 u (X^2)
  simp only [eval_pow,eval_X] at hs
  rw [hu] at hs
  exact ⟨2+5*s,by linear_combination 5*hs,⟨s,by ring⟩⟩

#print axioms conjugation_twice
#print axioms base_sqrt_neg_one
end
end IntegralTower
end BealCM.FiveFibre
