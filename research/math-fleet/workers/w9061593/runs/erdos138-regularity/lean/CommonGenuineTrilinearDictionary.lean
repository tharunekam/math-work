import CommonOriginalMembershipClass
import AnchoredFreimanLines
import TruePhysicalChartPackage

namespace E138Regularity.PhysicalProbeSampling
open Finset Complex E138Regularity.Higher
open scoped BigOperators

/-- From a full genuine trilinear rectangle package one can choose one
positive original marked set where its entire physical generator list is
represented by a single vector-valued, separately Freiman-six map with
a common domain. The finite dictionary costs at most 2^m in density. -/
theorem common_genuine_trilinear_dictionary {p q : ℕ} [Fact p.Prime] {I : Type*}
    (D : Finset ((Fin 2 → ZMod p) × ZMod p)) (F : (Fin 2 → ZMod p) → ZMod p → I → ZMod q)
    (c : TruePhysicalChartPackage 1 p I q) (v : ℕ) (r : ℝ)
    (g : c.genuine D F [Equiv.swap (0 : Fin 2) 0,Equiv.swap (0 : Fin 2) 1] v r) :
    ∃ (B : Finset (Fin c.models.length)) (H : Finset (Fin 2 → ZMod p))
      (T : Finset ((Fin 2 → ZMod p) × ZMod p)), T ⊆ c.sites ∧ H ⊆ c.directions ∧
      (c.sites.card:ℝ)/(2:ℝ)^c.models.length≤T.card ∧ T.card≤H.card*p ∧
      (∀ w ∈ T, w.1-c.origin ∈ H) ∧
      (∀ i w, IsAddFreimanHom 6 {x | Function.update w i x ∈ H} Set.univ
        (fun x (j : B) => AddChar.zmodAddEquiv.symm ((c.models.get j.1).2 (Function.update w i x)))) ∧
      ∀ h ∈ H, ∀ χ ∈ c.generators h, ∃ j : B, χ=(c.models.get j.1).2 h := by
  classical
  let domains (j : Fin c.models.length) := {w : (Fin 2 → ZMod p) × ZMod p | w.1-c.origin ∈ (c.models.get j).1}
  obtain ⟨B,T,sub,large,which⟩ := common_original_membership_class c.models.length c.sites domains
  let H := T.image (fun w => w.1-c.origin)
  have spec := (original_anchored_physical_sites c.origin c.directions c.heights D g.2.2.2.1).2.2
  have included (h : Fin 2 → ZMod p) (hh : h ∈ H) : h ∈ c.directions := by
    obtain ⟨w,hw,eq⟩ := mem_image.mp hh
    exact eq ▸ ((spec w.1 w.2).mp (sub hw)).1
  have iffDomain (h : Fin 2 → ZMod p) (hh : h ∈ H) (j : Fin c.models.length) :
      j ∈ B ↔ h ∈ (c.models.get j).1 := by
    obtain ⟨w,hw,eq⟩ := mem_image.mp hh
    rw [←eq]
    exact which w hw j
  let W := H.image (fun h => c.origin+h)
  have enclosed : T ⊆ W ×ˢ (univ : Finset (ZMod p)) := by
    intro w hw
    refine mem_product.mpr ⟨mem_image.mpr ⟨w.1-c.origin,mem_image_of_mem _ hw,?_⟩,mem_univ _⟩
    abel
  have bound : T.card≤H.card*p := calc
    _ ≤ (W ×ˢ (univ : Finset (ZMod p))).card := card_le_card enclosed
    _ = W.card*p := by simp [ZMod.card]
    _ ≤ _ := Nat.mul_le_mul_right _ Finset.card_image_le
  refine ⟨B,H,T,sub,fun h hh => included h hh,large,bound,fun _ hw => mem_image_of_mem _ hw,?_,?_⟩
  · intro i w
    apply freiman_coordinate_vector
    intro j
    let s := c.models.get j.1
    have laws := (g.2.1 s (List.get_mem _ _)).2
    have each (k : Fin 2) : FrequencyLines s.2 (Equiv.swap 0 k) s.1 :=
      laws _ (by fin_cases k <;> simp)
    exact IsAddFreimanHom.subset (fun h hh => (iffDomain _ hh j.1).mp j.2)
      (intrinsic_frequency_line_hom s.2 s.1 each i w) (fun _ _ => Set.mem_univ _)
  · intro h hh χ hχ
    obtain ⟨s,member,hm,eq⟩ := (g.2.2.1 h (included h hh)).2.2.2 χ hχ
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp member
    have on : h ∈ (c.models.get j).1 := by rwa [hj]
    exact ⟨⟨j,(iffDomain h hh j).mpr on⟩,by rwa [hj]⟩

end E138Regularity.PhysicalProbeSampling
