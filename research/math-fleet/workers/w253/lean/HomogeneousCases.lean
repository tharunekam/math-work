import HomogeneousRealized
import OMAReductions.R_opg_exact_colorings_of_graphs_R2_H1_R1

namespace Erickson.Homogeneous

open Finset
open OMA.S_opg_exact_colorings_of_graphs
open OMA.R_opg_exact_colorings_of_graphs_R2
open OMA.R_opg_exact_colorings_of_graphs_R2_H1_R1

/-- Apply the public marked-graph transfer theorem to an actual five-slot
two-class palette. Colors are restricted to the palette of the full graph. -/
theorem homogeneous {a b c m : Nat} (g : Modes) (hn : a+b ≤ 2*c)
    (hc : g.mass a b = c)
    (ok : ∀ i : Fin (a+1), ∀ j : Fin (b+1), g.mass i.val j.val ≠ m) : ¬ P c m := by
  classical
  let W := Vertex (Fin a) (Fin b)
  let K : Finset (Option (Colored (Fin a) (Fin b))) := realized (edge g) none (univ : Finset W)
  have belongs (u v : W) : edge g u v ∈ K := by
    change edge g u v ∈ realized (edge g) none univ
    rw [mem_realized]
    by_cases eq : u=v
    · left
      simp [edge,eq]
    · exact Or.inr ⟨u,mem_univ _,v,mem_univ _,eq,rfl⟩
  let e (u v : W) : ↥K := ⟨edge g u v,belongs u v⟩
  have e_base : (e none none).val = none := by simp [e,edge]
  have lift_mem (U : Finset W) (q : ↥K) :
      q ∈ realized e (e none none) U ↔ q.val ∈ realized (edge g) none U := by
    rw [mem_realized,mem_realized]
    constructor
    · rintro (hq | ⟨u,hu,v,hv,ne,col⟩)
      · exact Or.inl ((congrArg (fun z : ↥K => z.val) hq).trans e_base)
      · exact Or.inr ⟨u,hu,v,hv,ne,congrArg (fun z : ↥K => z.val) col⟩
    · rintro (hq | ⟨u,hu,v,hv,ne,col⟩)
      · exact Or.inl (Subtype.ext (hq.trans e_base.symm))
      · exact Or.inr ⟨u,hu,v,hv,ne,Subtype.ext col⟩
  have incl (U : Finset W) : realized (edge g) none U ⊆ K := by
    intro q h
    rw [mem_realized] at h
    rcases h with rfl | ⟨u,_,v,_,_,rfl⟩
    · exact Finset.mem_insert_self _ _
    · exact belongs u v
  have im (U : Finset W) :
      (realized e (e none none) U).image Subtype.val = realized (edge g) none U := by
    ext q
    rw [mem_image]
    constructor
    · rintro ⟨q',hq,rfl⟩
      exact (lift_mem U q').mp hq
    · intro hq
      exact ⟨⟨q,incl U hq⟩,(lift_mem U ⟨q,incl U hq⟩).mpr hq,rfl⟩
  have whole : K.card = c := by
    change (realized (edge g) none (univ : Finset W)).card = c
    rw [actual_palette_card g _ (mem_univ none)]
    simpa [W,leftSet,rightSet] using hc
  have cardK : Fintype.card ↥K = c := by simpa using whole
  apply avoid_iff_finite.mpr
  apply transfer (V := Fin a ⊕ Fin b) (by simpa using hn) cardK e
    (fun u v => Subtype.ext (edge_symm g u v))
  change realized e (e none none) univ = univ ∧
    ∀ U : Finset W, none ∈ U → (realized e (e none none) U).card ≠ m
  constructor
  · ext q
    exact iff_of_true ((lift_mem univ q).mpr q.property) (mem_univ q)
  · intro U hu
    rw [← card_image_of_injective _ Subtype.val_injective, im, actual_palette_card g U hu]
    have hl : (leftSet U).card ≤ a := by simpa using (Finset.card_le_univ (leftSet U))
    have hr : (rightSet U).card ≤ b := by simpa using (Finset.card_le_univ (rightSet U))
    exact ok ⟨_,Nat.lt_succ_of_le hl⟩ ⟨_,Nat.lt_succ_of_le hr⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_11_6 : ¬ P 11 6 :=
  homogeneous (a := 2) (b := 2) ⟨.shared,.unique,.shared,.unique,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_12_6 : ¬ P 12 6 :=
  homogeneous (a := 3) (b := 2) ⟨.shared,.unique,.off,.shared,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_13_7 : ¬ P 13 7 :=
  homogeneous (a := 3) (b := 2) ⟨.unique,.off,.shared,.unique,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_14_8 : ¬ P 14 8 :=
  homogeneous (a := 3) (b := 2) ⟨.shared,.unique,.shared,.unique,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_20_10 : ¬ P 20 10 :=
  homogeneous (a := 3) (b := 3) ⟨.shared,.unique,.unique,.unique,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_22_11 : ¬ P 22 11 :=
  homogeneous (a := 5) (b := 3) ⟨.off,.off,.unique,.unique,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_23_12 : ¬ P 23 12 :=
  homogeneous (a := 4) (b := 3) ⟨.off,.unique,.unique,.unique,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_24_12 : ¬ P 24 12 :=
  homogeneous (a := 4) (b := 3) ⟨.shared,.unique,.unique,.unique,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_35_18 : ¬ P 35 18 :=
  homogeneous (a := 5) (b := 3) ⟨.unique,.unique,.shared,.unique,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_48_24 : ¬ P 48 24 :=
  homogeneous (a := 6) (b := 4) ⟨.unique,.unique,.shared,.shared,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_60_30 : ¬ P 60 30 :=
  homogeneous (a := 6) (b := 6) ⟨.shared,.shared,.unique,.unique,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_61_31 : ¬ P 61 31 :=
  homogeneous (a := 11) (b := 2) ⟨.unique,.shared,.shared,.unique,.shared⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_74_38 : ¬ P 74 38 :=
  homogeneous (a := 6) (b := 6) ⟨.unique,.shared,.unique,.unique,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_109_55 : ¬ P 109 55 :=
  homogeneous (a := 12) (b := 3) ⟨.unique,.off,.unique,.unique,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_110_56 : ¬ P 110 56 :=
  homogeneous (a := 12) (b := 3) ⟨.unique,.shared,.unique,.unique,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_168_84 : ¬ P 168 84 :=
  homogeneous (a := 13) (b := 5) ⟨.unique,.unique,.unique,.shared,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_180_90 : ¬ P 180 90 :=
  homogeneous (a := 11) (b := 8) ⟨.unique,.off,.unique,.unique,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_181_91 : ¬ P 181 91 :=
  homogeneous (a := 10) (b := 9) ⟨.unique,.off,.unique,.unique,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_420_210 : ¬ P 420 210 :=
  homogeneous (a := 16) (b := 13) ⟨.unique,.off,.unique,.unique,.unique⟩
    (by decide) (by decide) (by decide)

end Erickson.Homogeneous
