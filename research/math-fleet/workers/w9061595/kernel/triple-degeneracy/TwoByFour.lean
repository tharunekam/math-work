import TwoByThree
namespace E19Sixteen.Lists
variable {α : Type}

/-- Four specified distinct representatives of a color list. -/
def Four (A : α → Prop) : Prop := ∃ a b c d,
  A a ∧ A b ∧ A c ∧ A d ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

private theorem after_one {A : α → Prop} (h : Four A) (x : α) :
    ThreeDifferent (fun a => A a ∧ a ≠ x) (fun a => A a ∧ a ≠ x) (fun a => A a ∧ a ≠ x) := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,ab,ac,ad,bc,bd,cd⟩ := h
  by_cases ea : a = x
  · subst x
    exact ⟨b,c,d,⟨hb,ab.symm⟩,⟨hc,ac.symm⟩,⟨hd,ad.symm⟩,bc,bd,cd⟩
  by_cases eb : b = x
  · subst x
    exact ⟨a,c,d,⟨ha,ab⟩,⟨hc,bc.symm⟩,⟨hd,bd.symm⟩,ac,ad,cd⟩
  by_cases ec : c = x
  · subst x
    exact ⟨a,b,d,⟨ha,ac⟩,⟨hb,bc⟩,⟨hd,cd.symm⟩,ab,ad,bd⟩
  exact ⟨a,b,c,⟨ha,ea⟩,⟨hb,eb⟩,⟨hc,ec⟩,ab,ac,bc⟩

/-- Eight arbitrary lists of size at least four properly edge-color K₂,₄. -/
theorem twoByFour (A B C D U V W Z : α → Prop) (hA : Four A) (hB : Four B)
    (hC : Four C) (hD : Four D) (hU : Four U) (hV : Four V) (hW : Four W) (hZ : Four Z) :
    ∃ a u b c d, A a ∧ U u ∧ a ≠ u ∧ (B b ∧ b ≠ a) ∧ (C c ∧ c ≠ a) ∧ (D d ∧ d ≠ a) ∧
      b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      ThreeDifferent (fun y => (V y ∧ y ≠ u) ∧ y ≠ b)
        (fun y => (W y ∧ y ≠ u) ∧ y ≠ c) (fun y => (Z y ∧ y ≠ u) ∧ y ≠ d) := by
  obtain ⟨a,_,_,_,ha,_⟩ := hA
  obtain ⟨u,_,_,⟨hu,ua⟩,_⟩ := after_one hU a
  obtain ⟨b,c,d,bc⟩ := twoByThree _ _ _ _ _ _ (after_one hB a) (after_one hC a) (after_one hD a)
    (after_one hV u) (after_one hW u) (after_one hZ u)
  exact ⟨a,u,b,c,d,ha,hu,ua.symm,bc⟩

#print axioms twoByFour
end E19Sixteen.Lists
