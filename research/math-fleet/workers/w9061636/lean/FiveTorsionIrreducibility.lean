import FiveProjectiveInertia
import FiveTranslationIrreducibility
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace BealCM.FiveFibre

def powerTorsion (G : Type*) [CommGroup G] (N : ℕ) : Subgroup G where
  carrier := {x | x^N=1}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by change (x*y)^N=1; simp [mul_pow,hx,hy]
  inv_mem' {x} hx := by change x⁻¹^N=1; simp [inv_pow,hx]

def torsionAction {G : Type*} [CommGroup G] (N : ℕ) (T : G→*G) :
    powerTorsion G N→*powerTorsion G N where
  toFun x := ⟨T x.val,by change T x.val ^ N=1; rw [←map_pow,x.property,map_one]⟩
  map_one' := Subtype.ext T.map_one
  map_mul' x y := Subtype.ext (T.map_mul x y)

/-- The five-adic identities on the *finite-order projective divisor classes*
themselves, allowing a quotient of pⁿ-torsion rather than any quotient of
the entire divisible group. -/
theorem torsion_inertia {k : Type*} [Field k] [CharP k 5] [IsAlgClosed k]
    (c r i : k) (hr : r^5-r= -2*c) (hi : i^2= -1) (N : ℕ) :
    letI := geometric_curve_dedekind c
    let T := torsionAction N (projectiveWildShift c 1)
    let Q := torsionAction N (projectiveReflect c r i hr hi)
    ∀ x, T (T (T (T x)))*T (T (T x))*T (T x)*T x*x=1 ∧
      T (Q (T x))=Q x ∧ Q (Q (Q (Q x)))=x := by
  haveI := geometric_curve_dedekind c
  intro x
  obtain ⟨hn,hc,hq⟩ := projective_inertia_identities c r i hr hi x.val
  exact ⟨Subtype.ext hn,Subtype.ext hc,Subtype.ext hq⟩

/-- No rank-two residual quotient of the actual geometric pⁿ-torsion on
which the two local operators act equivariantly can have a stable line.
Invertibility of the residual reflection follows from its fourth iterate. -/
theorem no_line_on_geometric_torsion_quotient {k K V : Type*}
    [Field k] [CharP k 5] [IsAlgClosed k] [Field K] [AddCommGroup V] [Module K V]
    (p n : ℕ) [CharP K p] (hp : 113≤p) (c r i : k) (hr : r^5-r= -2*c) (hi : i^2= -1) :
    letI := geometric_curve_dedekind c
    let G := powerTorsion (ProjectivePicZero (CurveRing c)) (p^n)
    let T := torsionAction (p^n) (projectiveWildShift c 1)
    let Q := torsionAction (p^n) (projectiveReflect c r i hr hi)
    ∀ (t q : V→ₗ[K]V) (π : G→*Multiplicative V)
      (_ : ∀ v:V, ∃ x:G, (π x).toAdd=v)
      (_ : ∀ x:G,(π (T x)).toAdd=t (π x).toAdd)
      (_ : ∀ x:G,(π (Q x)).toAdd=q (π x).toAdd)
      (W : Submodule K V) (_ : Module.finrank K W=1)
      (_ : ∀ v∈W,t v∈W) (_ : ∀ v∈W,q v∈W), False := by
  haveI := geometric_curve_dedekind c
  intro t q π surj equivT equivQ W hdim ht hq
  have hn (v : V) : t (t (t (t v)))+t (t (t v))+t (t v)+t v+v=0 := by
    obtain ⟨x,rfl⟩ := surj v
    have h := congrArg (fun y => (π y).toAdd) (torsion_inertia c r i hr hi (p^n) x).1
    simpa only [map_mul,map_one,Multiplicative.toAdd_mul,Multiplicative.toAdd_one,equivT] using h
  have hc (v : V) : t (q (t v))=q v := by
    obtain ⟨x,rfl⟩ := surj v
    simpa only [equivT,equivQ] using congrArg (fun y => (π y).toAdd)
      (torsion_inertia c r i hr hi (p^n) x).2.1
  have h₄ (v : V) : q (q (q (q v)))=v := by
    obtain ⟨x,rfl⟩ := surj v
    simpa only [equivQ] using congrArg (fun y => (π y).toAdd)
      (torsion_inertia c r i hr hi (p^n) x).2.2
  have hbij : Function.Bijective q := ⟨(show Function.LeftInverse (fun v => q (q (q v))) q from h₄).injective,
    fun v => ⟨q (q (q v)),h₄ v⟩⟩
  let q' := LinearEquiv.ofBijective q hbij
  have h₅ : (5:K)≠0 := by
    intro h
    have d := (CharP.cast_eq_zero_iff K p 5).mp h
    have := Nat.le_of_dvd (by decide : 0<5) d
    omega
  haveI : Nontrivial W := Module.nontrivial_of_finrank_pos (by rw [hdim]; decide)
  obtain ⟨w,hw⟩ := exists_ne (0:W)
  have hw' : (w:V)≠0 := fun h => hw (Subtype.ext h)
  obtain ⟨l,hl⟩ := exists_smul_eq_of_finrank_eq_one hdim hw (⟨t w.val,ht _ w.property⟩:W)
  obtain ⟨m,hm⟩ := exists_smul_eq_of_finrank_eq_one hdim hw (⟨q w.val,hq _ w.property⟩:W)
  exact BealCM.five_translation_no_eigenline h₅ t q' hn hc hw' l m
    (congrArg Subtype.val hl).symm (congrArg Subtype.val hm).symm

#print axioms torsion_inertia
#print axioms no_line_on_geometric_torsion_quotient
end BealCM.FiveFibre
