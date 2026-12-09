import FiveGeometricDedekind
import FiveCoordinateActions
import FiveTranslationFibre
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.FieldTheory.Finite.Basic

open scoped BigOperators

namespace BealCM.FiveFibre

/-- Pullback by translation through minus j sends the point ideal at (u,v)
to the ideal of (u+j,v). -/
def pullShift {k : Type*} [Field k] [CharP k 5] (c : k) (j : ZMod 5) :
    CurveRing c →+* CurveRing c :=
  let b := ZMod.castHom (dvd_refl 5) k
  wildShift c (-b j) (by simpa [←map_pow,ZMod.pow_card] using
    congrArg (fun t:k => -t) (congrArg b (ZMod.pow_card j)))

private theorem pull_point {k : Type*} [Field k] [CharP k 5] (c u v : k) (j : ZMod 5) :
    Ideal.map (pullShift c j) (pointIdeal c u v)=
      pointIdeal c (u+ZMod.castHom (dvd_refl 5) k j) v := by
  unfold pullShift
  obtain ⟨hx,hy,hc⟩ := wildShift_coordinates c
    (-ZMod.castHom (dvd_refl 5) k j) (by simp [←map_pow,ZMod.pow_card])
  simp [pointIdeal,Ideal.map_sup,Ideal.map_span,hx,hy,hc,sub_eq_add_neg,
    add_assoc,add_left_comm,add_comm]

/-- Horizontal norm as a multiplicative operation on integral ideals. -/
def orbitNorm {k : Type*} [Field k] [CharP k 5] (c : k) :
    Ideal (CurveRing c)→*Ideal (CurveRing c) where
  toFun I := ∏ j:ZMod 5,Ideal.map (pullShift c j) I
  map_one' := by simp
  map_mul' I J := by simp [Ideal.map_mul,Finset.prod_mul_distrib]

theorem point_orbitNorm {k : Type*} [Field k] [CharP k 5]
    (c u v : k) (he : v^2=u^5-u+c) :
    orbitNorm c (pointIdeal c u v)=Ideal.span {fibreY c-constantMap c v} := by
  haveI : CharP (CurveRing c) 5 := charP_of_injective_ringHom (constantMap c).injective 5
  let m := (constantMap c).comp (ZMod.castHom (dvd_refl 5) k)
  have hh := translation_orbit_principal m (fibreX c) (fibreY c) (constantMap c u)
    (constantMap c v) (constantMap c c) (genuine_curve_equation c)
    (by simpa only [map_pow,map_sub,map_add] using congrArg (constantMap c) he)
  simpa [orbitNorm,pull_point,pointIdeal,m,map_add] using hh

/-- The orbit norm of every nonzero integral ideal, including ideals at
arbitrary torsion divisor classes, is principal. Dedekind factorization
extends the explicit horizontal divisor identity to the full ideal monoid. -/
theorem all_orbit_norms_principal {k : Type*} [Field k] [CharP k 5] [IsAlgClosed k]
    (c : k) (I : Ideal (CurveRing c)) (hI : I≠⊥) :
    ∃ z : CurveRing c, orbitNorm c I=Ideal.span {z} := by
  haveI := geometric_curve_dedekind c
  have hp (P : Ideal (CurveRing c)) (hP : P.IsMaximal) :
      ∃ z : CurveRing c, orbitNorm c P=Ideal.span {z} := by
    haveI := hP
    obtain ⟨u,v,he,rfl⟩ := every_maximal_is_point c P
    exact ⟨_,point_orbitNorm c u v he⟩
  have list (l : Multiset (Ideal (CurveRing c))) (h : ∀ P∈l,P.IsMaximal) :
      ∃ z : CurveRing c, orbitNorm c l.prod=Ideal.span {z} := by
    induction l using Multiset.induction_on with
    | empty => exact ⟨1,by simp⟩
    | cons P l ih =>
      obtain ⟨a,ha⟩ := hp P (h P (by simp))
      obtain ⟨b,hb⟩ := ih (fun Q hQ => h Q (by simp [hQ]))
      exact ⟨a*b,by rw [Multiset.prod_cons,map_mul,ha,hb,Ideal.span_singleton_mul_span_singleton]⟩
  obtain ⟨z,hz⟩ := list (UniqueFactorizationMonoid.normalizedFactors I) (by
    intro P hP
    obtain ⟨pr,le⟩ := (Ideal.mem_normalizedFactors_iff hI).mp hP
    exact pr.isMaximal (fun he => hI (le_bot_iff.mp (he ▸ le))))
  exact ⟨z,by simpa [Ideal.prod_normalizedFactors_eq_self hI] using hz⟩

#print axioms point_orbitNorm
#print axioms all_orbit_norms_principal
end BealCM.FiveFibre
