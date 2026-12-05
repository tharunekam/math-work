import W34GraphConstraint
import W34SignedTransform

/-! # The target group of a perfect B3 graph has exponent dividing four -/

open scoped BigOperators

namespace W34GraphExponent

open W34GroupSigned W34GraphMoments W34GraphConstraint W34SignedTransform

variable {B C : Type*} [AddCommGroup B] [Fintype B] [DecidableEq B]
    [AddCommGroup C] [Fintype C] [DecidableEq C]

omit [AddCommGroup B] [AddCommGroup C] [Fintype C] in
theorem mem_labels {f : B → C} {p : B × C} :
    p ∈ labels f ↔ p.2=f p.1 := by
  classical
  constructor
  · rintro hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    rfl
  · intro hp
    exact Finset.mem_image.mpr ⟨p.1,Finset.mem_univ _,Prod.ext rfl hp.symm⟩

theorem kill_of_constant {f : B → C} (hS : signedSupport (labels f)=Finset.univ)
    (z : ℤ) (hz : ∀ i, z • f i = z • f 0) (y : C) : z • y=0 := by
  classical
  have hall (w : C) : z • w=z • f 0 := by
    have hm : ((0:B),w) ∈ signedSupport (labels f) := by rw [hS]; simp
    obtain ⟨⟨⟨u,v⟩,q⟩,ht⟩ := mem_signedSupport.mp hm
    obtain ⟨hu,hv,hq,he⟩ := mem_tripleFiber.mp ht
    have hy := congrArg Prod.snd he
    change u.2+v.2-q.2=w at hy
    rw [← hy,mem_labels.mp hu,mem_labels.mp hv,mem_labels.mp hq,smul_sub,smul_add]
    simp only [hz, add_sub_cancel_right]
  have hzero : z • f 0=0 := by simpa using (hall 0).symm
  exact (hall y).trans hzero

theorem target_order {f : B → C} (hB3 : IsB3 (labels f))
    (hS : signedSupport (labels f)=Finset.univ) :
    2*(Fintype.card C:ℤ)=(Fintype.card B:ℤ)^2-(Fintype.card B:ℤ)+2 := by
  have h := perfect_order_identity hB3 hS
  rw [card_labels,Fintype.card_prod] at h
  push_cast at h
  have hpos : (0:ℝ)<(Fintype.card B:ℝ) := by exact_mod_cast Fintype.card_pos
  have he : (Fintype.card B:ℝ)*(2*(Fintype.card C:ℝ)) =
      (Fintype.card B:ℝ)*((Fintype.card B:ℝ)^2-(Fintype.card B:ℝ)+2) := by
    nlinarith only [h]
  exact_mod_cast mul_left_cancel₀ (ne_of_gt hpos) he

theorem four_smul_eq_zero {f : B → C} (hB3 : IsB3 (labels f))
    (hS : signedSupport (labels f)=Finset.univ)
    (hd : Function.Surjective (fun a : B => a+a)) (y : C) : (4:ℤ) • y=0 := by
  have hk := kill_of_constant hS (2*(Fintype.card B:ℤ)-2)
    (fun i => constant_of_bijective_double hB3 hS hd 0 i) y
  have hc : (Fintype.card C:ℤ) • y=0 := by
    simpa using (card_nsmul_eq_zero (x:=y))
  have hz : (4:ℤ)=4*(Fintype.card C:ℤ)-
      (Fintype.card B:ℤ)*(2*(Fintype.card B:ℤ)-2) := by
    nlinarith only [target_order hB3 hS]
  calc
    (4:ℤ) • y = (4*(Fintype.card C:ℤ)-(Fintype.card B:ℤ)*(2*(Fintype.card B:ℤ)-2)) • y :=
      congrArg (fun n : ℤ => n • y) hz
    _ = 0 := by rw [sub_zsmul,mul_zsmul,mul_zsmul,hc,hk]; simp

end W34GraphExponent
