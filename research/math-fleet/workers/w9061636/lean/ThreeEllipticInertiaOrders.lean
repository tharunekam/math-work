import ThreeEllipticAutomorphisms
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

open WeierstrassCurve

namespace BealCM

noncomputable def threeTranslationEquiv (K : Type*) [Field K] [CharP K 3] :
    ZMod 3 ≃ {r : K // r^3=r} := by
  let f := ZMod.castHom (dvd_refl 3) K
  have hall : ∀ a : ZMod 3, a^3=a := by decide
  let g (a : ZMod 3) : {r : K // r^3=r} :=
    ⟨f a,by simpa using congrArg f (hall a)⟩
  refine Equiv.ofBijective g ⟨?_,?_⟩
  · intro a b h
    exact f.injective (congrArg Subtype.val h)
  · rintro ⟨r,hr⟩
    rcases (three_translation_iff r).mp hr with h|h|h
    · exact ⟨0,Subtype.ext (by simpa [g] using h.symm)⟩
    · exact ⟨1,Subtype.ext (by simpa [g] using h.symm)⟩
    · exact ⟨-1,Subtype.ext (by simpa [g] using h.symm)⟩

/-- Separate the fourth-root scaling and the translation of every actual
Weierstrass automorphism of the special fibre. -/
noncomputable def threeStabilizerEquiv (K : Type*) [Field K] [CharP K 3] :
    MulAction.stabilizer (VariableChange K) (threeSpecialElliptic K) ≃
      rootsOfUnity 4 K × {r : K // r^3=r} where
  toFun C :=
    let h := (three_special_variable_change_iff C.val).mp C.property
    (⟨C.val.u,(mem_rootsOfUnity' 4 C.val.u).mpr h.2.2.1⟩,⟨C.val.r,h.2.2.2⟩)
  invFun p :=
    ⟨threeSpecialChange p.1.val p.2.val,
      (three_special_variable_change_iff _).mpr
        ⟨rfl,rfl,(mem_rootsOfUnity' 4 p.1.val).mp p.1.property,p.2.property⟩⟩
  left_inv C := by
    obtain ⟨hs,ht,_,_⟩ := (three_special_variable_change_iff C.val).mp C.property
    apply Subtype.ext
    change threeSpecialChange C.val.u C.val.r=C.val
    rcases C with ⟨⟨u,r,s,t⟩,h⟩
    change s=0 at hs
    change t=0 at ht
    subst s; subst t; rfl
  right_inv p := by rcases p with ⟨⟨u,hu⟩,⟨r,hr⟩⟩; rfl

/-- Exact order of the full elliptic automorphism group over any
characteristic-three field containing a primitive fourth root. -/
theorem three_special_stabilizer_order {K : Type*} [Field K] [CharP K 3]
    (ζ : K) (hζ : IsPrimitiveRoot ζ 4) :
    Nat.card (MulAction.stabilizer (VariableChange K) (threeSpecialElliptic K))=12 := by
  rw [Nat.card_congr (threeStabilizerEquiv K),Nat.card_prod,hζ.card_rootsOfUnity,
    ← Nat.card_congr (threeTranslationEquiv K),Nat.card_zmod]
  decide

def ellipticChangeScalar (K : Type*) [Field K] : VariableChange K →* Kˣ where
  toFun C := C.u
  map_one' := rfl
  map_mul' _ _ := rfl

/-- An inertia subgroup with an order-four differential scalar has order four
or is the entire group of order twelve. In the order-four case the witnessing
element itself generates the group. -/
theorem three_special_inertia_orders {K : Type*} [Field K] [CharP K 3]
    (ζ : K) (hζ : IsPrimitiveRoot ζ 4)
    (H : Subgroup (MulAction.stabilizer (VariableChange K) (threeSpecialElliptic K)))
    (g : H) (hg : orderOf g.val.val.u=4) :
    (Nat.card H=4 ∧ orderOf g=4) ∨ (Nat.card H=12 ∧ H=⊤) := by
  let G := MulAction.stabilizer (VariableChange K) (threeSpecialElliptic K)
  let φ : H →* Kˣ := ((ellipticChangeScalar K).comp G.subtype).comp H.subtype
  have hm : orderOf (φ g)=4 := hg
  have hgo : 4∣orderOf g := by rw [← hm]; exact orderOf_map_dvd φ g
  have hgH := orderOf_dvd_natCard g
  have h₄ : 4∣Nat.card H := hgo.trans hgH
  have hfull := three_special_stabilizer_order ζ hζ
  have h₁₂ : Nat.card H∣12 := hfull ▸ H.card_subgroup_dvd_card
  have hcases : Nat.card H=4 ∨ Nat.card H=12 := by
    have hle := Nat.le_of_dvd (by decide : 0<12) h₁₂
    generalize hN : Nat.card H=n at *
    interval_cases n <;> norm_num at *
  rcases hcases with h|h
  · left; refine ⟨h,?_⟩
    rw [h] at hgH
    exact Nat.dvd_antisymm hgH hgo
  · right; refine ⟨h,?_⟩
    apply H.index_eq_one.mp
    have hi := H.index_mul_card
    rw [h,hfull] at hi
    omega

#print axioms three_special_stabilizer_order
#print axioms three_special_inertia_orders
end BealCM
