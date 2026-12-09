import FiveTorsionIrreducibility

namespace BealCM.FiveFibre

/-- A geometric specialization need only be injective for the complete
binary-dihedral identities to hold on generic torsion. -/
theorem inertia_on_subgroup {G H : Type*} [CommGroup G] [CommGroup H]
    (s : G→* H) (inj : Function.Injective s) (T Q : G→*G) (t q : H→*H)
    (eqT : ∀x,s (T x)=t (s x)) (eqQ : ∀x,s (Q x)=q (s x))
    (laws : ∀x,t (t (t (t x)))*t (t (t x))*t (t x)*t x*x=1 ∧
      t (q (t x))=q x ∧ q (q (q (q x)))=x) (x : G) :
    T (T (T (T x)))*T (T (T x))*T (T x)*T x*x=1 ∧
      T (Q (T x))=Q x ∧ Q (Q (Q (Q x)))=x := by
  obtain ⟨hn,hr,hq⟩ := laws (s x)
  exact ⟨inj (by simpa only [map_mul,map_one,eqT] using hn),
    inj (by simpa only [eqT,eqQ] using hr),inj (by simpa only [eqQ] using hq)⟩

/-- Any residual quotient of generic torsion that embeds equivariantly into
the special projective pⁿ-torsion has no common invariant line. -/
theorem irreducible_of_injective_specialization {k K V G : Type*}
    [Field k] [CharP k 5] [IsAlgClosed k] [Field K] [AddCommGroup V] [Module K V] [CommGroup G]
    (p n : ℕ) [CharP K p] (hp : 113≤p) (c r i : k) (hr : r^5-r= -2*c) (hi : i^2= -1) :
    letI := geometric_curve_dedekind c
    let H := powerTorsion (ProjectivePicZero (CurveRing c)) (p^n)
    let T₀ := torsionAction (p^n) (projectiveWildShift c 1)
    let Q₀ := torsionAction (p^n) (projectiveReflect c r i hr hi)
    ∀ (s : G→*H) (_:Function.Injective s) (T Q : G→*G)
      (_:∀x,s (T x)=T₀ (s x)) (_:∀x,s (Q x)=Q₀ (s x))
      (t q : V→ₗ[K]V) (π : G→*Multiplicative V)
      (_:∀v:V,∃x:G,(π x).toAdd=v) (_:∀x:G,(π (T x)).toAdd=t (π x).toAdd)
      (_:∀x:G,(π (Q x)).toAdd=q (π x).toAdd)
      (W : Submodule K V) (_:Module.finrank K W=1)
      (_:∀v∈W,t v∈W) (_:∀v∈W,q v∈W), False := by
  haveI := geometric_curve_dedekind c
  intro s inj T Q eT eQ t q π surj equivT equivQ W hdim ht hq
  have relations := inertia_on_subgroup s inj T Q _ _ eT eQ (torsion_inertia c r i hr hi (p^n))
  have hn (v : V) : t (t (t (t v)))+t (t (t v))+t (t v)+t v+v=0 := by
    obtain ⟨x,rfl⟩ := surj v
    simpa only [map_mul,map_one,Multiplicative.toAdd_mul,Multiplicative.toAdd_one,equivT] using
      congrArg (fun y => (π y).toAdd) (relations x).1
  have hc (v : V) : t (q (t v))=q v := by
    obtain ⟨x,rfl⟩ := surj v
    simpa only [equivT,equivQ] using congrArg (fun y => (π y).toAdd) (relations x).2.1
  have h₄ (v : V) : q (q (q (q v)))=v := by
    obtain ⟨x,rfl⟩ := surj v
    simpa only [equivQ] using congrArg (fun y => (π y).toAdd) (relations x).2.2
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

#print axioms inertia_on_subgroup
#print axioms irreducible_of_injective_specialization
end BealCM.FiveFibre
