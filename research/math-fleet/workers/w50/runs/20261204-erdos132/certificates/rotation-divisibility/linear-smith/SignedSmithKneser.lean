import MiscYD.AddCombi.Kneser.Kneser

namespace Erdos132.SignedSmithKneser

open Finset
open scoped Classical Pointwise

variable {G : Type*} [AddCommGroup G] [Fintype G]

private theorem image_differences {J : Type*} [AddCommGroup J] (f : G →+ J) (A : Finset G) :
    (A - A).image f = A.image f - A.image f := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hw
    exact mem_sub.mpr ⟨f a, mem_image_of_mem _ ha, f b, mem_image_of_mem _ hb, (map_sub f _ _).symm⟩
  · intro hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hx
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨x-y, mem_sub.mpr ⟨_, hx, _, hy, rfl⟩, map_sub f _ _⟩

/-- The additive step of the signed Smith-group theorem. The geometric
bank-maxima inequality is required only in the quotient by the stabilizer,
although it holds in every quotient. The site finset is translated to contain
zero; its generated group is the entire ambient group. -/
theorem difference_eq_univ (S : Finset G) (zero_mem : (0 : G) ∈ S)
    (spans : AddSubgroup.closure (S : Set G) = ⊤)
    (cap : ∀ H : AddSubgroup G,
      let B := S.image (QuotientAddGroup.mk' H)
      2 ≤ B.card → (B-B).card + 2 ≤ 2*B.card) :
    S-S = univ := by
  classical
  let D := S-S
  have dz : (0 : G) ∈ D := mem_sub.mpr ⟨0,zero_mem,0,zero_mem,sub_self _⟩
  have dn : D.Nonempty := ⟨_,dz⟩
  let H := AddAction.stabilizer G (D : Set G)
  let f : G →+ G ⧸ H := QuotientAddGroup.mk' H
  let B := S.image f
  have im : D.image f = B-B := image_differences f S
  have ap0 : (D.image f).addStab = 0 := Finset.addStab_image_coe_quotient dn
  have ap : (B + -B).addStab = 0 := by
    rw [← sub_eq_add_neg, ← im]
    exact ap0
  have lower : 2*B.card ≤ (B-B).card + 1 := by
    simpa [ap, two_mul, sub_eq_add_neg] using (Finset.add_kneser B (-B))
  have small : B.card ≤ 1 := by
    by_contra large
    have hc : (B-B).card+2 ≤ 2*B.card := cap H (by omega : 2 ≤ B.card)
    omega
  have bz : (0 : G ⧸ H) ∈ B := mem_image.mpr ⟨0,zero_mem,map_zero f⟩
  have contained : (S : Set G) ⊆ H := by
    intro x hx
    have fx : f x ∈ B := mem_image_of_mem _ hx
    have eq : f x = 0 := by
      first | exact (Finset.card_le_one.mp small) _ fx _ bz
            | exact (Finset.card_le_one.mp small) fx bz
    exact (QuotientAddGroup.eq_zero_iff x).mp eq
  have allH : H = ⊤ := by
    apply top_unique
    rw [← spans]
    exact AddSubgroup.closure_le.mpr contained
  apply Finset.eq_univ_of_forall
  intro x
  have hx : x ∈ D.addStab := by
    change x ∈ (D.addStab : Set G)
    rw [Finset.coe_addStab dn]
    change x ∈ H
    simp [allH]
  have end_mem := (Finset.mem_addStab' dn).mp hx dz
  simpa [D] using end_mem

#print axioms difference_eq_univ

end Erdos132.SignedSmithKneser
