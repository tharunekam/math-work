import ThreeGeometricTate
import ThreeQuarticPointHom
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace BealCM

/-- The wild norm, tame square and conjugacy are polynomial identities
already on the genuine pⁿ-torsion subgroup of each elliptic component. -/
theorem three_point_torsion_identities {k : Type*} [Field k] [CharP k 3] [DecidableEq k]
    (u a b s : k) (h₂ : u^2=-1) (h₄ : u^4=1) (ha : a≠0)
    (hb : b^3+a*b=0) (hb₀ : b≠0) (hs : s^3+a*s=0) (N : ℕ) :
    let T := endOnPointTorsion N (threeTranslateHom a b ha hb)
    let Q := endOnPointTorsion N (threeQuarticPointHom u a s h₄ ha hs)
    (∀ x, T (T x)+T x+x=0) ∧ (∀ x, Q (Q x)= -x) ∧ (∀ x, Q (T x)=T (T (Q x))) := by
  let T := threeTranslateHom a b ha hb
  constructor
  · intro x
    apply Subtype.ext
    change T (T x.val)+T x.val+x.val=0
    apply (three_translate_fixed_iff a b ha hb hb₀ _).mp
    change T (T (T x.val)+T x.val+x.val)=T (T x.val)+T x.val+x.val
    simp only [map_add]
    have hh : T (T (T x.val))=x.val := three_translate_cube a b ha hb x.val
    rw [hh]
    abel
  constructor
  · intro x; exact Subtype.ext (three_quartic_square_on_points u a s h₂ h₄ ha hs x.val)
  · intro x; exact Subtype.ext (three_point_dicyclic_relation u a b s h₂ h₄ ha hb hs x.val)

/-- These three identities pass to every surjective additive equivariant
quotient. In particular the norm is zero as an operator, a statement that
continues to hold after arbitrary extensions of residual scalar fields. -/
theorem dicyclic_identities_on_quotient {W V : Type*} [AddCommGroup W] [AddCommGroup V]
    (T Q : W →+ W) (t q : V →+ V) (P : W →+ V) (surj : Function.Surjective P)
    (ht : ∀ w, P (T w)=t (P w)) (hq : ∀ w, P (Q w)=q (P w))
    (hN : ∀ x, T (T x)+T x+x=0) (hS : ∀ x, Q (Q x)= -x)
    (hC : ∀ x, Q (T x)=T (T (Q x))) :
    (∀ x, t (t x)+t x+x=0) ∧ (∀ x, q (q x)= -x) ∧ (∀ x, q (t x)=t (t (q x))) := by
  constructor
  · intro v; obtain ⟨x,rfl⟩ := surj v
    simpa only [map_add,ht,map_zero] using congrArg P (hN x)
  constructor
  · intro v; obtain ⟨x,rfl⟩ := surj v
    simpa only [hq,map_neg] using congrArg P (hS x)
  · intro v; obtain ⟨x,rfl⟩ := surj v
    simpa only [ht,hq] using congrArg P (hC x)

/-- A common invariant line for the two inertia generators would have a
wild eigenvalue l satisfying l²+l+1=0 and l²=l. Since the tame generator
is invertible, this is impossible outside residue characteristic three. -/
theorem dicyclic_no_invariant_line {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (h₃ : (3:K)≠0) (T Q : V →ₗ[K] V)
    (hN : ∀ x, T (T x)+T x+x=0) (hS : ∀ x, Q (Q x)= -x)
    (hC : ∀ x, Q (T x)=T (T (Q x))) (W : Submodule K V) (hd : Module.finrank K W=1)
    (ht : ∀ x∈W, T x∈W) (hq : ∀ x∈W, Q x∈W) : False := by
  haveI : Nontrivial W := Module.nontrivial_of_finrank_pos (by rw [hd]; decide)
  obtain ⟨w,hw⟩ := exists_ne (0:W)
  have hn : (w:V)≠0 := fun h => hw (Subtype.ext h)
  obtain ⟨l,hl⟩ := exists_smul_eq_of_finrank_eq_one hd hw (⟨T w.val,ht _ w.property⟩ : W)
  obtain ⟨m,hm⟩ := exists_smul_eq_of_finrank_eq_one hd hw (⟨Q w.val,hq _ w.property⟩ : W)
  have ht' : T w.val=l • w.val := (congrArg Subtype.val hl).symm
  have hq' : Q w.val=m • w.val := (congrArg Subtype.val hm).symm
  have norm : (l^2+l+1) • w.val=0 := by
    simpa [ht',map_smul,smul_smul,add_smul,pow_two] using hN w.val
  have hnorm := (smul_eq_zero.mp norm).resolve_right hn
  have hm₀ : m≠0 := by
    intro h
    have hs := hS w.val
    rw [hq',h,zero_smul,map_zero] at hs
    exact hn (neg_eq_zero.mp hs.symm)
  have conj : (l*m-m*l^2) • w.val=0 := by
    rw [sub_smul,sub_eq_zero]
    simpa [ht',hq',map_smul,smul_smul,pow_two,mul_assoc] using hC w.val
  have hc := (smul_eq_zero.mp conj).resolve_right hn
  have hl₀ : l≠0 := by intro h; rw [h] at hnorm; simpa using hnorm
  have hp : (m*l)*(1-l)=0 := by linear_combination hc
  have hl₁ : l=1 := by
    have hh := (mul_eq_zero.mp hp).resolve_left (mul_ne_zero hm₀ hl₀)
    exact (sub_eq_zero.mp hh).symm
  rw [hl₁] at hnorm
  apply h₃
  linear_combination hnorm

/-- Matrix formulation of absolute irreducibility on a two-coordinate
residual quotient. Every scalar extension is included explicitly. -/
theorem dicyclic_absolute_inertia {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (h₃ : (3:L)≠0)
    (T Q : Matrix (Fin 2) (Fin 2) K) (hN : T^2+T+1=0)
    (hS : Q^2= -1) (hC : Q*T=T^2*Q) (W : Submodule L (Fin 2 → L))
    (ht : ∀ x∈W, (f.mapMatrix T).mulVecLin x∈W)
    (hq : ∀ x∈W, (f.mapMatrix Q).mulVecLin x∈W) : W=⊥ ∨ W=⊤ := by
  let ψ : Matrix (Fin 2) (Fin 2) K →+* Module.End L (Fin 2 → L) :=
    Matrix.toLinAlgEquiv'.toAlgHom.toRingHom.comp f.mapMatrix
  have n₁ := congrArg ψ hN
  have s₁ := congrArg ψ hS
  have c₁ := congrArg ψ hC
  simp only [map_add,map_pow,map_one,map_zero,map_neg,map_mul] at n₁ s₁ c₁
  have norm (x) : ψ T (ψ T x)+ψ T x+x=0 := by
    simpa [pow_two,Module.End.mul_apply] using LinearMap.congr_fun n₁ x
  have sqr (x) : ψ Q (ψ Q x)= -x := by
    simpa [pow_two,Module.End.mul_apply] using LinearMap.congr_fun s₁ x
  have conj (x) : ψ Q (ψ T x)=ψ T (ψ T (ψ Q x)) := by
    simpa [pow_two,Module.End.mul_apply] using LinearMap.congr_fun c₁ x
  by_cases hb : W=⊥
  · exact Or.inl hb
  · right; by_contra htop
    haveI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hb
    have hpos : 0<Module.finrank L W := Module.finrank_pos
    have hlt := Submodule.finrank_lt htop
    have hdim : Module.finrank L (Fin 2 → L)=2 := by simp
    rw [hdim] at hlt
    exact dicyclic_no_invariant_line h₃ (ψ T) (ψ Q) norm sqr conj W (by omega) ht hq

#print axioms three_point_torsion_identities
#print axioms dicyclic_identities_on_quotient
#print axioms dicyclic_no_invariant_line
#print axioms dicyclic_absolute_inertia
end BealCM
