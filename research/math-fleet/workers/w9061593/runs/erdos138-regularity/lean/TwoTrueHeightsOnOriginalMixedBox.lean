import FreezeTrueMixedOriginalHeights
import SelectTwoRichOriginalHeights
import PhysicalOriginalHeightPairLaw

namespace E138Regularity.PhysicalProbeSampling
open Finset OMA.AP4Counting E138Regularity.Higher E138Regularity.OriginalMixedMark
open scoped BigOperators

/-- A positive three-dimensional set of original sites is interpolated
by the same two distinct original heights. The two values belong to the
same actual mixed row, and each of their four original corners is present. -/
structure OriginalAnchoredHeightPairBox {I : Type*} {p out J : ℕ} [Fact p.Prime]
    {c : TruePhysicalChartPackage 1 p I out} {γ δ : ℝ}
    (Γ : FrozenOriginalDirectionRectangle J c γ δ) (A : Finset ((Fin 2 → ZMod p) × ZMod p))
    (F : (Fin 2 → ZMod p) → ZMod p → (I → ZMod out)) where
  box : OriginalAffineMixedHeightBox Γ A F
  first : Fin J
  second : Fin J
  fieldDistinct : box.baseHeight+second.val • Γ.step≠box.baseHeight+first.val • Γ.step
  marks : Finset ((Fin Γ.w × Fin Γ.h) × Fin J)
  mass : ((δ*γ)^3/196608)*(((Γ.w*Γ.h)*J:ℕ):ℝ)≤marks.card
  anchors : ∀ u ∈ marks, u ∈ box.marks ∧ (u.1,first) ∈ box.marks ∧ (u.1,second) ∈ box.marks
  interpolation : ∀ u ∈ marks, ∀ i : I,
    let h := Γ.direction u.1
    let M (k : Fin J) := mixed (fun w => F w (box.baseHeight+k.val • Γ.step)) c.origin h i
    ((second.val:ZMod out)-(first.val:ZMod out))*M u.2 =
      ((second.val:ZMod out)-(u.2.val:ZMod out))*M first+
      ((u.2.val:ZMod out)-(first.val:ZMod out))*M second

theorem two_true_heights_on_original_mixed_box {I : Type*} {p out J : ℕ} [Fact p.Prime]
    {c : TruePhysicalChartPackage 1 p I out} {γ δ : ℝ}
    (Γ : FrozenOriginalDirectionRectangle J c γ δ) (A : Finset ((Fin 2 → ZMod p) × ZMod p))
    (F : (Fin 2 → ZMod p) → ZMod p → (I → ZMod out))
    (B : OriginalAffineMixedHeightBox Γ A F) (d : 0<δ*γ) (jp : 0<J)
    (heightRoom : 16≤(δ*γ)*(J:ℝ)) (pairRoom : 8192≤(δ*γ)^3*(J:ℝ)) :
    Nonempty (OriginalAnchoredHeightPairBox Γ A F) := by
  classical
  let X := Fin Γ.w × Fin Γ.h
  have xp : 0<Fintype.card X := by
    rw [show Fintype.card X=Γ.w*Γ.h by simp [X]]
    exact Nat.mul_pos (jp.trans_le Γ.xshape.1) (jp.trans_le Γ.yshape.1)
  have x1 : 1≤(Fintype.card X:ℝ) := by exact_mod_cast (show 1≤Fintype.card X from xp)
  have pop : (δ*γ)*(Fintype.card X:ℝ)*J≤B.marks.card := by
    simpa [X,Nat.cast_mul,mul_assoc] using B.mass
  have room (a : ℝ) (ap : 0≤a) : a*(J:ℝ)≤a*(Fintype.card X:ℝ)*J := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left x1 ap
  obtain ⟨s,t,ne,S,sMass,holds⟩ := select_two_rich_original_heights B.marks d xp jp pop heightRoom
    (heightRoom.trans (room _ d.le)) (pairRoom.trans (room _ (by positivity)))
  have stepVal : 0<Γ.step.val := by
    apply Nat.pos_of_ne_zero
    intro hx
    apply Γ.nonzero
    apply ZMod.val_injective
    simpa using hx
  have fit : J≤p := calc
    J = 1*J := by simp
    _ ≤ Γ.step.val*J := Nat.mul_le_mul_right J stepVal
    _ ≤ 48*(Γ.step.val*J) := by omega
    _ ≤ p := Γ.drift
  refine ⟨⟨B,s,t,distinct_original_height_pair fit B.baseHeight Γ.step Γ.nonzero s t ne,S,?_,holds,?_⟩⟩
  · simpa [X,Nat.cast_mul,mul_assoc] using sMass
  · intro u hu i
    obtain ⟨atU,atS,atT⟩ := holds u hu
    let h := Γ.direction u.1
    let M (k : Fin J) := mixed (fun w => F w (B.baseHeight+k.val • Γ.step)) c.origin h i
    have value (k : Fin J) (hk : (u.1,k) ∈ B.marks) :
        M k=B.intercept u.1 i+(k.val:ZMod out)*(c.vertical h Γ.step i) := by
      simpa only [M,Pi.add_apply,Pi.smul_apply,nsmul_eq_mul] using
        congrFun (B.actual (u.1,k) hk).2.2.2.2 i
    change ((t.val:ZMod out)-(s.val:ZMod out))*M u.2=
      ((t.val:ZMod out)-(u.2.val:ZMod out))*M s+((u.2.val:ZMod out)-(s.val:ZMod out))*M t
    rw [value u.2 atU,value s atS,value t atT]
    ring

end E138Regularity.PhysicalProbeSampling
