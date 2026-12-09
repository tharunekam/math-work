import ThreeNodeNormalisation
import Mathlib.LinearAlgebra.Dimension.Free

namespace BealCM

/-- Matching sections on the two components of a curve with one rational
separating node, for a chosen identification of their fibres at the node. -/
def matchingNodeSections {k M N U V : Type*} [Field k]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    (atLeft : M →ₗ[k] U) (atRight : N →ₗ[k] V) (glue : U ≃ₗ[k] V) : Submodule k (M×N) where
  carrier := {p | glue (atLeft p.1)=atRight p.2}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change glue (atLeft (x.1+y.1))=atRight (x.2+y.2)
    simp [map_add,hx,hy]
  smul_mem' c x hx := by
    change glue (atLeft (c • x.1))=atRight (c • x.2)
    simp [hx]

/-- Any two identifications of the one-dimensional fibres at a single
separating node differ by scalar multiplication. The scalar extends to
the entire second component, so it can be absorbed in the section matching. -/
theorem node_gluing_scalar {k U V : Type*} [Field k]
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [Nontrivial V]
    (hV : Module.finrank k V=1) (e f : U ≃ₗ[k] V) :
    ∃ c : kˣ, ∀ u, f u=(c:k) • e u := by
  let T := e.symm.trans f
  obtain ⟨c,hc,_⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hV T.toLinearMap
  have happ (v : V) : T v=c • v := by
    have h := LinearMap.congr_fun hc v
    simpa using h
  have hn : c≠0 := by
    intro h
    obtain ⟨v,hv⟩ := exists_ne (0:V)
    apply hv
    apply T.injective
    rw [happ,h,zero_smul,T.map_zero]
  exact ⟨Units.mk0 c hn,fun u => by simpa [T] using happ (e u)⟩

/-- Changing the gluing scalar gives an explicit linear isomorphism of
matching sections. The first component is unchanged and the second is
multiplied by the single nonzero scalar that matches the two fibre maps. -/
noncomputable def nodeMatchingEquiv {k M N U V : Type*} [Field k]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [Nontrivial V]
    (a : M →ₗ[k] U) (b : N →ₗ[k] V) (hV : Module.finrank k V=1) (e f : U ≃ₗ[k] V) :
    matchingNodeSections a b e ≃ₗ[k] matchingNodeSections a b f := by
  classical
  obtain ⟨c,hc⟩ := node_gluing_scalar hV e f
  refine {
    toFun := fun x => ⟨(x.val.1,(c:k) • x.val.2),?_⟩
    invFun := fun y => ⟨(y.val.1,(↑c⁻¹:k) • y.val.2),?_⟩
    left_inv := ?_
    right_inv := ?_
    map_add' := ?_
    map_smul' := ?_ }
  · change f (a x.val.1)=b ((c:k) • x.val.2)
    rw [hc,map_smul]
    exact congrArg (fun z => (c:k) • z) x.property
  · change e (a y.val.1)=b ((↑c⁻¹:k) • y.val.2)
    have hy : f (a y.val.1)=b y.val.2 := y.property
    rw [hc] at hy
    rw [map_smul,← hy,smul_smul,c.inv_mul,one_smul]
  · intro x; apply Subtype.ext; ext <;> simp [smul_smul]
  · intro y; apply Subtype.ext; ext <;> simp [smul_smul]
  · intro x y; apply Subtype.ext; ext <;> simp [smul_add]
  · intro t x; apply Subtype.ext; ext <;> simp [smul_smul,mul_comm]

#print axioms node_gluing_scalar
#print axioms nodeMatchingEquiv
end BealCM
