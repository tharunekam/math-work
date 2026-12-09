import FivePrincipalRoots
import Mathlib.NumberTheory.Padics.RingHoms

namespace BealCM.FiveFibre.FormalPicard

private theorem preserve_one {R S : Type*} [CommRing R] [CommRing S]
    (I : Ideal R) (J : Ideal S) (f : R→+*S) (h : I≤J.comap f) (x : R)
    (hx : Ideal.Quotient.mk I x=1) : Ideal.Quotient.mk J (f x)=1 := by
  have hx' : x-1∈I := Ideal.Quotient.eq_zero_iff_mem.mp (by simp [hx])
  have hf : f (x-1)∈J := h hx'
  have eq := Ideal.Quotient.eq_zero_iff_mem.mpr hf
  simpa [sub_eq_zero] using eq

/-- In two completed charts, a transition function trivial modulo the
closed fibre is itself a coboundary if its n-th power is trivialized by
local units reducing to one. The proof actually produces both local
trivializers and makes them agree on the overlap. -/
theorem principal_transition_coboundary {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (I : Ideal A) (J : Ideal B) (K : Ideal C) [HenselianRing A I] [HenselianRing B J] [HenselianRing C K]
    (f : A→+*C) (g : B→+*C) (hf : I≤K.comap f) (hg : J≤K.comap g)
    (n : ℕ) (hn : n≠0) (hi : IsUnit (n:A⧸I)) (hj : IsUnit (n:B⧸J)) (hk : IsUnit (n:C⧸K))
    (x : A) (y : B) (u : C) (hx : Ideal.Quotient.mk I x=1)
    (hy : Ideal.Quotient.mk J y=1) (hu : Ideal.Quotient.mk K u=1) (he : f x=u^n*g y) :
    ∃ (a : A) (b : B), Ideal.Quotient.mk I a=1 ∧ Ideal.Quotient.mk J b=1 ∧
      IsUnit a ∧ IsUnit b ∧ a^n=x ∧ b^n=y ∧ f a=u*g b := by
  obtain ⟨a,⟨ha,hap⟩,_⟩ := principal_root I n hn hi x hx
  obtain ⟨b,⟨hb,hbp⟩,_⟩ := principal_root J n hn hj y hy
  haveI : IsLocalHom (Ideal.Quotient.mk I) := isLocalHom_of_le_jacobson (HenselianRing.jac (R:=A) (I:=I))
  haveI : IsLocalHom (Ideal.Quotient.mk J) := isLocalHom_of_le_jacobson (HenselianRing.jac (R:=B) (I:=J))
  refine ⟨a,b,ha,hb,(isUnit_map_iff _ _).mp (by rw [ha]; exact isUnit_one),
    (isUnit_map_iff _ _).mp (by rw [hb]; exact isUnit_one),hap,hbp,?_⟩
  apply principal_power_injective K n hn hk
  · exact preserve_one I K f hf a ha
  · rw [map_mul,hu,preserve_one J K g hg b hb,one_mul]
  · rw [←map_pow,hap,mul_pow,←map_pow,hbp,he]

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
/-- The characteristic exponent of the registered residual representation
is a unit on every Z₅-algebra, including all completed chart overlaps. -/
theorem registered_exponent_unit (p n : ℕ) (hp : p.Prime) (hlt : 113≤p)
    (A : Type*) [CommRing A] [Algebra ℤ_[5] A] : IsUnit (((p^n:ℕ):A)) := by
  have h : IsUnit (p:ℤ_[5]) := by
    by_contra hu
    have hd := (PadicInt.norm_lt_one_iff_dvd (p:ℤ_[5])).mp (PadicInt.not_isUnit_iff.mp hu)
    have hz := (PadicInt.pow_p_dvd_int_iff (p:=5) 1 (p:ℤ)).mp (by simpa using hd)
    have hz' : (5:ℤ)∣(p:ℤ) := by simpa using hz
    have ha : 5∣p := by exact_mod_cast hz'
    rcases (Nat.dvd_prime hp).mp ha with h|h <;> omega
  simpa using (h.pow n).map (algebraMap ℤ_[5] A)

#print axioms principal_transition_coboundary
#print axioms registered_exponent_unit
end BealCM.FiveFibre.FormalPicard
