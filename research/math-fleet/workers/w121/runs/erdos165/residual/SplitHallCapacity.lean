import RamseySignedPartialSplitting

namespace Erdos165.SplitHallCapacity

open Erdos165.SignedPartialSplitting

variable {V : Type*} [DecidableEq V]

/-- Unsplit reference vertices excluded by the chosen outside set. -/
noncomputable def unsplitBlocked (E : V → V → Prop) (S X U : Finset V) : Finset V := by
  classical
  exact (S \ X).filter (fun s => ∃ u ∈ U, E s u)

/-- Split fibers excluded because the outside set meets both forbidden labels. -/
noncomputable def splitBlocked (E sign : V → V → Prop) (X U : Finset V) : Finset V := by
  classical
  exact X.filter (fun x => ∃ u ∈ U, ∃ v ∈ U,
    E x u ∧ E x v ∧ ¬ (sign x u ↔ sign x v))

theorem mem_unsplitBlocked (E : V → V → Prop) (S X U : Finset V) (x : V) :
    x ∈ unsplitBlocked E S X U ↔ x ∈ S \ X ∧ ∃ u ∈ U, E x u := by
  classical
  simp [unsplitBlocked]

theorem mem_splitBlocked (E sign : V → V → Prop) (X U : Finset V) (x : V) :
    x ∈ splitBlocked E sign X U ↔
      x ∈ X ∧ ∃ u ∈ U, ∃ v ∈ U, E x u ∧ E x v ∧ ¬ (sign x u ↔ sign x v) := by
  classical
  simp [splitBlocked]

/-- A represented split fiber has constant forbidden label on its
represented unsplit neighbors. -/
theorem projected_sign_constant (E sign : V → V → Prop)
    (W S X Y : Finset V) (D : Finset (V × Bool))
    (hX : X ⊆ S) (hD : D ⊆ splitVertices W X Y)
    (hi : Independent (splitRel E X sign) D)
    {x u v : V} (hx : x ∈ D.image Prod.fst)
    (hu : u ∈ D.image Prod.fst \ S) (hv : v ∈ D.image Prod.fst \ S)
    (he1 : E x u) (he2 : E x v) :
    sign x u ↔ sign x v := by
  classical
  obtain ⟨p, hp, hpx⟩ := Finset.mem_image.mp hx
  obtain ⟨q, hq, hqu⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hu).1
  obtain ⟨r, hr, hrv⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hv).1
  have hqX : q.1 ∉ X := by
    intro h
    apply (Finset.mem_sdiff.mp hu).2
    rw [← hqu]
    exact hX h
  have hrX : r.1 ∉ X := by
    intro h
    apply (Finset.mem_sdiff.mp hv).2
    rw [← hrv]
    exact hX h
  have hq0 := unsplit_label W X Y (hD hq) hqX
  have hr0 := unsplit_label W X Y (hD hr) hrX
  have h1 := projected_sign E sign X D hi hp hq
    (by simpa only [hpx, hqu] using he1)
  have h2 := projected_sign E sign X D hi hp hr
    (by simpa only [hpx, hrv] using he2)
  rw [hpx, hqu, hq0] at h1
  rw [hpx, hrv, hr0] at h2
  tauto

/-- Both kinds of blocked reference vertices are absent from the
projection. Counting the remaining reference part proves the upper
half of the exact signed Hall profile. -/
theorem projected_hall_upper (E sign : V → V → Prop)
    (W S X Y : Finset V) (D : Finset (V × Bool)) (P U : Finset V)
    (hX : X ⊆ S) (hD : D ⊆ splitVertices W X Y)
    (hi : Independent (splitRel E X sign) D)
    (hP : P = D.image Prod.fst) (hU : U = P \ S) :
    P.card + (unsplitBlocked E S X U).card + (splitBlocked E sign X U).card
      ≤ S.card + U.card := by
  classical
  let A := unsplitBlocked E S X U
  let B := splitBlocked E sign X U
  have hAS : A ⊆ S := by
    intro x hx
    exact (Finset.mem_sdiff.mp ((mem_unsplitBlocked E S X U x).mp hx).1).1
  have hBS : B ⊆ S := by
    intro x hx
    exact hX ((mem_splitBlocked E sign X U x).mp hx).1
  have hab : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro x ha hb
    exact (Finset.mem_sdiff.mp ((mem_unsplitBlocked E S X U x).mp ha).1).2
      ((mem_splitBlocked E sign X U x).mp hb).1
  have hdis : Disjoint (P ∩ S) (A ∪ B) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx h
    have hxP := (Finset.mem_inter.mp hx).1
    rcases Finset.mem_union.mp h with ha | hb
    · obtain ⟨ha, u, hu, heu⟩ := (mem_unsplitBlocked E S X U x).mp ha
      have hx' : x ∈ D.image Prod.fst \ X := by
        refine Finset.mem_sdiff.mpr ⟨?_, (Finset.mem_sdiff.mp ha).2⟩
        simpa only [hP] using hxP
      have hu' : u ∈ D.image Prod.fst \ X := by
        rw [hU] at hu
        refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
        · simpa only [hP] using (Finset.mem_sdiff.mp hu).1
        · exact fun hux => (Finset.mem_sdiff.mp hu).2 (hX hux)
      exact projected_unsplit_independent E sign X D hi x hx' u hu' heu
    · obtain ⟨_, u, hu, v, hv, heu, hev, hne⟩ :=
        (mem_splitBlocked E sign X U x).mp hb
      have hx' : x ∈ D.image Prod.fst := by simpa only [hP] using hxP
      have hu' : u ∈ D.image Prod.fst \ S := by simpa only [hU, hP] using hu
      have hv' : v ∈ D.image Prod.fst \ S := by simpa only [hU, hP] using hv
      exact hne (projected_sign_constant E sign W S X Y D hX hD hi hx' hu' hv' heu hev)
  have hsubset : (P ∩ S) ∪ (A ∪ B) ⊆ S := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (Finset.mem_inter.mp hx).2
    · rcases Finset.mem_union.mp hx with hx | hx
      · exact hAS hx
      · exact hBS hx
  have hcard := Finset.card_le_card hsubset
  rw [Finset.card_union_of_disjoint hdis, Finset.card_union_of_disjoint hab] at hcard
  have hpart : (P ∩ S) ∪ U = P := by
    rw [hU]
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hpartdis : Disjoint (P ∩ S) U := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hu
    rw [hU] at hu
    exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_inter.mp hx).2
  have hpartcard := congrArg Finset.card hpart
  rw [Finset.card_union_of_disjoint hpartdis] at hpartcard
  change P.card + A.card + B.card ≤ S.card + U.card
  omega

/-- A simultaneous signing satisfying every outside Hall demand
keeps the split graph's independence number at most |S|. -/
theorem rankLE_of_hall_signing (E sign : V → V → Prop)
    (W S X Y : Finset V) (hX : X ⊆ S) (hXW : X ⊆ W \ Y)
    (hHall : ∀ U ⊆ (W \ Y) \ S, Independent E U →
      U.card ≤ (unsplitBlocked E S X U).card + (splitBlocked E sign X U).card) :
    RankLE (splitRel E X sign) (splitVertices W X Y) S.card := by
  classical
  intro D hD hi
  let P := D.image Prod.fst
  let U := P \ S
  have hUs : U ⊆ (W \ Y) \ S := by
    intro u hu
    have hu' := Finset.mem_sdiff.mp hu
    obtain ⟨p, hp, hpu⟩ := Finset.mem_image.mp hu'.1
    refine Finset.mem_sdiff.mpr ⟨?_, hu'.2⟩
    rw [← hpu]
    exact projection_mem W X Y hXW (hD hp)
  have hUi : Independent E U := by
    intro u hu v hv he
    have hu' := Finset.mem_sdiff.mp hu
    have hv' := Finset.mem_sdiff.mp hv
    exact projected_unsplit_independent E sign X D hi u
      (Finset.mem_sdiff.mpr ⟨hu'.1, fun hx => hu'.2 (hX hx)⟩) v
      (Finset.mem_sdiff.mpr ⟨hv'.1, fun hx => hv'.2 (hX hx)⟩) he
  have hbound := hHall U hUs hUi
  have hprofile := projected_hall_upper E sign W S X Y D P U hX hD hi rfl rfl
  have hDcard : P.card = D.card := by
    exact Finset.card_image_of_injOn (projection_inj E sign W X Y D hD hi)
  rw [hDcard] at hprofile
  omega

/-- The finite extremal envelope forces a Hall deficit for every signing
whenever the split graph is oversized. -/
theorem oversized_split_forces_hall_deficit (E sign : V → V → Prop)
    (W S X Y : Finset V) (n : ℕ)
    (hX : X ⊆ S) (hXW : X ⊆ W \ Y)
    (hE : TriangleFree E) (hs : ∀ u v, sign u v ↔ sign v u)
    (horder : ∀ (R : (V × Bool) → (V × Bool) → Prop)
      (T : Finset (V × Bool)), TriangleFree R → RankLE R T S.card → T.card ≤ n)
    (hsize : n < (W \ Y).card + X.card) :
    ∃ U ⊆ (W \ Y) \ S, Independent E U ∧
      (unsplitBlocked E S X U).card + (splitBlocked E sign X U).card < U.card := by
  classical
  by_contra h
  have hHall : ∀ U ⊆ (W \ Y) \ S, Independent E U →
      U.card ≤ (unsplitBlocked E S X U).card + (splitBlocked E sign X U).card := by
    intro U hU hi
    by_contra hn
    exact h ⟨U, hU, hi, by omega⟩
  have hc := horder _ _ (split_triangleFree E X sign hE hs)
    (rankLE_of_hall_signing E sign W S X Y hX hXW hHall)
  rw [splitVertices_card] at hc
  omega

/-- Finite union bound after removing a common subset of bad signings.
No independence of bad events is required. -/
theorem avoid_of_restricted_card_budget {Q J : Type*} [DecidableEq Q] [DecidableEq J]
    (F C : Finset Q) (K : Finset J) (A : J → Finset Q)
    (hb : ∑ j ∈ K, (A j \ C).card < (F \ C).card) :
    ∃ q ∈ F, ∀ j ∈ K, q ∉ A j := by
  classical
  by_contra h
  have hsub : F \ C ⊆ K.biUnion (fun j => A j \ C) := by
    intro q hq
    have hex : ∃ j ∈ K, q ∈ A j := by
      by_contra hn
      exact h ⟨q, (Finset.mem_sdiff.mp hq).1, by
        intro j hj hqj
        exact hn ⟨j, hj, hqj⟩⟩
    obtain ⟨j, hj, hqj⟩ := hex
    exact Finset.mem_biUnion.mpr ⟨j, hj,
      Finset.mem_sdiff.mpr ⟨hqj, (Finset.mem_sdiff.mp hq).2⟩⟩
  have hle : (F \ C).card ≤ ∑ j ∈ K, (A j \ C).card := by
    exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le)
  omega

end Erdos165.SplitHallCapacity

#print axioms Erdos165.SplitHallCapacity.mem_unsplitBlocked
#print axioms Erdos165.SplitHallCapacity.mem_splitBlocked
#print axioms Erdos165.SplitHallCapacity.projected_sign_constant
#print axioms Erdos165.SplitHallCapacity.projected_hall_upper
#print axioms Erdos165.SplitHallCapacity.rankLE_of_hall_signing
#print axioms Erdos165.SplitHallCapacity.oversized_split_forces_hall_deficit
#print axioms Erdos165.SplitHallCapacity.avoid_of_restricted_card_budget
