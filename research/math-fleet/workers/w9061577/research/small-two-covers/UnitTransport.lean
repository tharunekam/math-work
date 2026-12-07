import Mathlib

namespace W9061577.UnitTransport

structure Quartic where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ

def Quartic.eval {K : Type*} [CommRing K] (F : Quartic) (s t : K) : K :=
  (F.a : K)*s^4+(F.b : K)*s^3*t+(F.c : K)*s^2*t^2+(F.d : K)*s*t^3+(F.e : K)*t^4

def Represents (F : Quartic) (h : ℤ) : Prop := ∃ s t : ℤ, F.eval s t = h

private theorem linear_vanish {K : Type*} [Field K] (F : Quartic) (U V : K)
    (aff : ∀ x : K, F.eval x 1 = 0 → U*x+V=0)
    (inf : F.eval (1 : K) 0 = 0 → U=0)
    (s t : K) (h : F.eval s t = 0) : U*s+V*t=0 := by
  by_cases ht : t = 0
  · subst t
    have hx : (F.a : K)*s^4=0 := by simpa [Quartic.eval] using h
    rcases mul_eq_zero.mp hx with ha | hs
    · have h₁ : F.eval (1 : K) 0=0 := by simpa [Quartic.eval] using ha
      simp [inf h₁]
    · have hz : s=0 := by
        by_contra hh
        exact (pow_ne_zero 4 hh) hs
      simp [hz]
  · let x := s/t
    have hs : x*t=s := div_mul_cancel₀ s ht
    have hprod : t^4*F.eval x 1=0 := by
      calc
        _ = F.eval (x*t) t := by unfold Quartic.eval; ring
        _ = 0 := by rw [hs,h]
    have hx := (mul_eq_zero.mp hprod).resolve_left (pow_ne_zero 4 ht)
    calc
      _ = U*(x*t)+V*t := by rw [hs]
      _ = (U*x+V)*t := by ring
      _ = 0 := by rw [aff x hx,zero_mul]

theorem adjugate_dvd (p : ℕ) [Fact p.Prime] (F : Quartic) (U V : ℤ)
    (aff : ∀ x : ZMod p, F.eval x 1 = 0 → (U : ZMod p)*x+(V : ZMod p)=0)
    (inf : F.eval (1 : ZMod p) 0 = 0 → (U : ZMod p)=0)
    (s t : ℤ) (h : F.eval (s : ZMod p) (t : ZMod p) = 0) :
    (p : ℤ) ∣ U*s+V*t := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  simpa using linear_vanish F (U : ZMod p) (V : ZMod p) aff inf (s : ZMod p) (t : ZMod p) h

theorem quotient_mod (p : ℕ) [Fact p.Prime] (F : Quartic) (s t k : ℤ)
    (h : F.eval s t = (p : ℤ)*k) : F.eval (s : ZMod p) (t : ZMod p)=0 := by
  have hv := congrArg (Int.castRingHom (ZMod p)) h
  simpa [Quartic.eval] using hv

theorem transport (F G : Quartic) (h a b c d : ℤ) (hh : h ≠ 0)
    (identity : ∀ u v : ℤ, F.eval (a*u+b*v) (c*u+d*v)=h*G.eval u v)
    (lattice : ∀ s t : ℤ, F.eval s t=h → ∃ u v : ℤ, s=a*u+b*v ∧ t=c*u+d*v) :
    Represents F h ↔ Represents G 1 := by
  constructor
  · rintro ⟨s,t,hst⟩
    obtain ⟨u,v,hs,ht⟩ := lattice s t hst
    refine ⟨u,v,?_⟩
    rw [hs,ht,identity] at hst
    apply (mul_left_cancel₀ hh)
    simpa using hst
  · rintro ⟨u,v,huv⟩
    exact ⟨a*u+b*v,c*u+d*v,by rw [identity,huv,mul_one]⟩

end W9061577.UnitTransport
