import ClassifierPetersen

/-!
# The double cover of the Petersen graph on five distant centers

Here the two-sheet property is proved by counting transversal lines
through one, two, and three of the five groups.
-/

namespace Cage70.Petersen

open Finset Erdos64Cage35 Cage70.PartialHall

variable {R : Matrix35} {S : Finset Vertex35}

/-- The transversal lines at a given point. -/
def through (R : Matrix35) (S : Finset Vertex35) (x : Vertex35) : Finset Vertex35 :=
  pencil R x ∩ transversals R S

/-- The transversal lines meeting one group. -/
def hits (R : Matrix35) (S : Finset Vertex35) (a : Vertex35) : Finset Vertex35 :=
  (groupAt R a).biUnion (through R S)

/-- The fiber over the omitted pair of groups. -/
def omitting (R : Matrix35) (S : Finset Vertex35) (a b : Vertex35) : Finset Vertex35 :=
  transversals R S \ (hits R S a ∪ hits R S b)

theorem through_iff {x z : Vertex35} :
    z ∈ through R S x ↔ R x z = true ∧ z ∈ transversals R S := by
  simp only [through, pencil, mem_inter, mem_filter, mem_univ, true_and]

theorem hits_sub (R : Matrix35) (S : Finset Vertex35) (a : Vertex35) :
    hits R S a ⊆ transversals R S := by
  intro z hz
  obtain ⟨x, _, hx⟩ := mem_biUnion.mp hz
  exact (through_iff.mp hx).2

theorem center_eq_of_incident (hs : Five R S) {a b x z : Vertex35}
    (ha : a ∈ S) (hb : b ∈ S) (hx : x ∈ groupAt R a)
    (hbz : R b z = true) (hxz : R x z = true) : a = b := by
  by_contra hab
  have hbx : b ≠ x := fun e => group_not_center hs ha hx (e ▸ hb)
  have hxb : x ∈ groupAt R b :=
    mem_filter.mpr ⟨mem_univ _, hbx, z, hbz, hxz⟩
  exact Finset.disjoint_left.mp (groups_disjoint hs ha hb hab) hx hxb

/-- Every noncentral point lies on two transversal lines. -/
theorem through_card (h : ValidInc 35 R) (hs : Five R S) {a x : Vertex35}
    (ha : a ∈ S) (hx : x ∈ groupAt R a) : (through R S x).card = 2 := by
  obtain ⟨hax, l, hal, hxl⟩ := (mem_filter.mp hx).2
  have hl : l ∈ pencil R x := mem_filter.mpr ⟨mem_univ _, hxl⟩
  have eq : through R S x = (pencil R x).erase l := by
    ext z
    rw [through_iff, mem_erase]
    constructor
    · rintro ⟨hxz, hz⟩
      refine ⟨?_, mem_filter.mpr ⟨mem_univ _, hxz⟩⟩
      intro he
      subst z
      exact transversal_not_center ha hz hal
    · rintro ⟨hne, hz⟩
      have hxz := (mem_filter.mp hz).2
      refine ⟨hxz, mem_compl.mpr ?_⟩
      intro hcenter
      obtain ⟨b, hb, hbz⟩ := mem_biUnion.mp hcenter
      have hbz' := (mem_filter.mp hbz).2
      have hab := center_eq_of_incident hs ha hb hx hbz' hxz
      subst b
      exact hne (h.pair a x z l hax hbz' hxz hal hxl)
  rw [eq, card_erase_of_mem hl]
  have row : (pencil R x).card = 3 := h.rows x
  rw [row]

theorem through_disjoint (h : ValidInc 35 R) {a : Vertex35} (ha : a ∈ S) :
    (groupAt R a : Set Vertex35).PairwiseDisjoint (through R S) := by
  intro x hx y hy hxy
  apply Finset.disjoint_left.mpr
  intro z hxz hyz
  exact hxy (transversal_group_unique h ha (through_iff.mp hxz).2 hx hy
    (through_iff.mp hxz).1 (through_iff.mp hyz).1)

/-- Twelve of the twenty transversals hit a given group. -/
theorem hits_card (h : ValidInc 35 R) (hs : Five R S) {a : Vertex35} (ha : a ∈ S) :
    (hits R S a).card = 12 := by
  rw [hits, card_biUnion (through_disjoint h ha)]
  calc
    _ = ∑ _x ∈ groupAt R a, 2 := by
      apply Finset.sum_congr rfl
      intro x hx
      exact through_card h hs ha hx
    _ = 12 := by rw [Finset.sum_const, smul_eq_mul, group_card h a]

theorem cross_transversal (hs : Five R S) {a b x y z : Vertex35}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hx : x ∈ groupAt R a) (hy : y ∈ groupAt R b)
    (hxz : R x z = true) (hyz : R y z = true) : z ∈ transversals R S := by
  apply mem_compl.mpr
  intro hz
  obtain ⟨c, hc, hcz⟩ := mem_biUnion.mp hz
  have hcz' := (mem_filter.mp hcz).2
  have hac := center_eq_of_incident hs ha hc hx hcz' hxz
  have hbc := center_eq_of_incident hs hb hc hy hcz' hyz
  exact hab (hac.trans hbc.symm)

theorem cross_through_singleton (h : ValidInc 35 R) (hs : Five R S)
    {a b x : Vertex35} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hx : x ∈ groupAt R a) :
    (through R S x ∩ hits R S b).card = 1 := by
  obtain ⟨y, ⟨hy, hxy, z, hxz, hyz⟩, huniq⟩ := unique_cross_neighbor h hs ha hb hab hx
  have ht := cross_transversal hs ha hb hab hx hy hxz hyz
  apply Finset.card_eq_one.mpr
  refine ⟨z, ?_⟩
  ext w
  rw [mem_inter, mem_singleton]
  constructor
  · rintro ⟨hxw, hw⟩
    obtain ⟨u, hu, huw⟩ := mem_biUnion.mp hw
    have hxu : x ≠ u := by
      intro he
      subst u
      exact Finset.disjoint_left.mp (groups_disjoint hs ha hb hab) hx hu
    have hxw' := (through_iff.mp hxw).1
    have huw' := (through_iff.mp huw).1
    have huy := huniq u ⟨hu, hxu, w, hxw', huw'⟩
    subst u
    exact h.pair x y w z hxy hxw' huw' hxz hyz
  · rintro rfl
    exact ⟨through_iff.mpr ⟨hxz, ht⟩, mem_biUnion.mpr
      ⟨y, hy, through_iff.mpr ⟨hyz, ht⟩⟩⟩

/-- Each pair of groups co-occurs on six transversal lines. -/
theorem hits_inter_card (h : ValidInc 35 R) (hs : Five R S)
    {a b : Vertex35} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    (hits R S a ∩ hits R S b).card = 6 := by
  let f := fun x => through R S x ∩ hits R S b
  have eq : hits R S a ∩ hits R S b = (groupAt R a).biUnion f := by
    ext z
    constructor
    · intro hz
      obtain ⟨hza, hzb⟩ := mem_inter.mp hz
      obtain ⟨x, hx, hxz⟩ := mem_biUnion.mp hza
      exact mem_biUnion.mpr ⟨x, hx, mem_inter.mpr ⟨hxz, hzb⟩⟩
    · intro hz
      obtain ⟨x, hx, hxz⟩ := mem_biUnion.mp hz
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨x, hx, (mem_inter.mp hxz).1⟩, (mem_inter.mp hxz).2⟩
  have dj : (groupAt R a : Set Vertex35).PairwiseDisjoint f := by
    intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact Finset.disjoint_left.mp (through_disjoint h ha hx hy hxy)
      (mem_inter.mp hz).1 (mem_inter.mp hz').1
  rw [eq, card_biUnion dj]
  calc
    _ = ∑ _x ∈ groupAt R a, 1 := by
      apply Finset.sum_congr rfl
      intro x hx
      exact cross_through_singleton h hs ha hb hab hx
    _ = 6 := by rw [Finset.sum_const, smul_eq_mul, group_card h a]

/-- Every omitted pair labels exactly two transversal lines. -/
theorem omitting_card (h : ValidInc 35 R) (hs : Five R S)
    {a b : Vertex35} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    (omitting R S a b).card = 2 := by
  have sub : hits R S a ∪ hits R S b ⊆ transversals R S :=
    Finset.union_subset (hits_sub R S a) (hits_sub R S b)
  have count := Finset.card_union_add_card_inter (hits R S a) (hits R S b)
  rw [hits_card h hs ha, hits_card h hs hb, hits_inter_card h hs ha hb hab] at count
  rw [omitting, card_sdiff_of_subset sub, transversal_count h hs]
  omega

/-- The center groups hit by a transversal and its Petersen label. -/
def colors (R : Matrix35) (S : Finset Vertex35) (z : Vertex35) : Finset Vertex35 :=
  S.filter (fun a => z ∈ hits R S a)

def label (R : Matrix35) (S : Finset Vertex35) (z : Vertex35) : Finset Vertex35 :=
  S \ colors R S z

def fiber (R : Matrix35) (S Q : Finset Vertex35) : Finset Vertex35 :=
  (transversals R S).filter (fun z => label R S z = Q)

theorem colors_sub (R : Matrix35) (S : Finset Vertex35) (z : Vertex35) :
    colors R S z ⊆ S := Finset.filter_subset _ _

theorem color_of_incident {a x z : Vertex35} (ha : a ∈ S) (hx : x ∈ groupAt R a)
    (hxz : z ∈ through R S x) : a ∈ colors R S z :=
  mem_filter.mpr ⟨ha, mem_biUnion.mpr ⟨x, hx, hxz⟩⟩

theorem incident_group (h : ValidInc 35 R) (hs : Five R S) {x z : Vertex35}
    (hz : z ∈ transversals R S) (hxz : R x z = true) :
    ∃ a ∈ S, x ∈ groupAt R a := by
  have nx : x ∉ S := fun hx => transversal_not_center hx hz hxz
  have hu : x ∈ S.biUnion (groupAt R) := by
    rw [group_partition h hs]
    exact mem_compl.mpr nx
  exact mem_biUnion.mp hu

theorem colors_card (h : ValidInc 35 R) (hs : Five R S) {z : Vertex35}
    (hz : z ∈ transversals R S) : (colors R S z).card = 3 := by
  have hits_point : ∀ a ∈ colors R S z, ∃ x, x ∈ groupAt R a ∧ R x z = true := by
    intro a ha
    obtain ⟨x, hx, hxz⟩ := mem_biUnion.mp (mem_filter.mp ha).2
    exact ⟨x, hx, (through_iff.mp hxz).1⟩
  choose pt hpt using hits_point
  apply Eq.trans _ (h.cols z)
  apply Finset.card_bij pt
  · intro a ha
    exact mem_filter.mpr ⟨mem_univ _, (hpt a ha).2⟩
  · intro a ha b hb he
    by_contra hab
    have x : pt a ha ∈ groupAt R b := he.symm ▸ (hpt b hb).1
    exact Finset.disjoint_left.mp
      (groups_disjoint hs (mem_filter.mp ha).1 (mem_filter.mp hb).1 hab) (hpt a ha).1 x
  · intro x hx
    have hxz := (mem_filter.mp hx).2
    obtain ⟨a, ha, hxa⟩ := incident_group h hs hz hxz
    have hac := color_of_incident ha hxa (through_iff.mpr ⟨hxz, hz⟩)
    exact ⟨a, hac, transversal_group_unique h ha hz (hpt a hac).1 hxa (hpt a hac).2 hxz⟩

theorem label_card (h : ValidInc 35 R) (hs : Five R S) {z : Vertex35}
    (hz : z ∈ transversals R S) : (label R S z).card = 2 := by
  rw [label, card_sdiff_of_subset (colors_sub R S z), hs.size, colors_card h hs hz]

/-- Every vertex of the Petersen graph on the centers has a two-element fiber. -/
theorem fiber_card (h : ValidInc 35 R) (hs : Five R S)
    {Q : Finset Vertex35} (hq : Q ⊆ S) (hsize : Q.card = 2) :
    (fiber R S Q).card = 2 := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hsize
  have ha : a ∈ S := hq (by simp)
  have hb : b ∈ S := hq (by simp)
  have eq : fiber R S {a, b} = omitting R S a b := by
    ext z
    rw [fiber, mem_filter, omitting, mem_sdiff, mem_union]
    constructor
    · rintro ⟨hz, he⟩
      have hna := (mem_sdiff.mp (show a ∈ label R S z by rw [he]; simp)).2
      have hnb := (mem_sdiff.mp (show b ∈ label R S z by rw [he]; simp)).2
      refine ⟨hz, ?_⟩
      rintro (hza | hzb)
      · exact hna (mem_filter.mpr ⟨ha, hza⟩)
      · exact hnb (mem_filter.mpr ⟨hb, hzb⟩)
    · rintro ⟨hz, hn⟩
      refine ⟨hz, Eq.symm (Finset.eq_of_subset_of_card_le ?_ ?_)⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_sdiff.mpr ⟨ha, fun hm => hn (Or.inl (mem_filter.mp hm).2)⟩
        · have hx' := mem_singleton.mp hx
          subst x
          exact mem_sdiff.mpr ⟨hb, fun hm => hn (Or.inr (mem_filter.mp hm).2)⟩
      · exact le_of_eq (by rw [label_card h hs hz, Finset.card_pair hab])
  rw [eq, omitting_card h hs ha hb hab]

/-- Projected labels of lines through one noncentral point are disjoint:
the partner's label is precisely the original three colors minus the
color of that point. -/
theorem partner_label (h : ValidInc 35 R) (hs : Five R S)
    {a x z w : Vertex35} (ha : a ∈ S) (hx : x ∈ groupAt R a)
    (hz : z ∈ through R S x) (hw : w ∈ through R S x) (hne : z ≠ w) :
    label R S w = (colors R S z).erase a := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro b hb
    obtain ⟨hba, hbc⟩ := mem_erase.mp hb
    have hbs := (mem_filter.mp hbc).1
    apply mem_sdiff.mpr
    refine ⟨hbs, ?_⟩
    intro hb'
    obtain ⟨l, hl⟩ := card_eq_one.mp (cross_through_singleton h hs ha hbs hba.symm hx)
    have hzl : z ∈ through R S x ∩ hits R S b :=
      mem_inter.mpr ⟨hz, (mem_filter.mp hbc).2⟩
    have hwl : w ∈ through R S x ∩ hits R S b :=
      mem_inter.mpr ⟨hw, (mem_filter.mp hb').2⟩
    rw [hl, mem_singleton] at hzl hwl
    exact hne (hzl.trans hwl.symm)
  · apply le_of_eq
    rw [label_card h hs (through_iff.mp hw).2, card_erase_of_mem (color_of_incident ha hx hz),
      colors_card h hs (through_iff.mp hz).2]

theorem projected_disjoint (h : ValidInc 35 R) (hs : Five R S)
    {z w : Vertex35} (hz : z ∈ transversals R S) (hw : w ∈ transversals R S)
    (hedge : linked (fun l p => R p l) z w) :
    Disjoint (label R S z) (label R S w) := by
  obtain ⟨hne, x, hxz, hxw⟩ := hedge
  obtain ⟨a, ha, hx⟩ := incident_group h hs hz hxz
  rw [partner_label h hs ha hx (through_iff.mpr ⟨hxz, hz⟩)
    (through_iff.mpr ⟨hxw, hw⟩) hne]
  apply Finset.disjoint_left.mpr
  intro b hb hb'
  exact (mem_sdiff.mp hb).2 (mem_erase.mp hb').2

/-- The local covering property: for each neighboring Petersen label
there is exactly one incident neighbor in the corresponding fiber. -/
theorem unique_lift (h : ValidInc 35 R) (hs : Five R S) {z : Vertex35}
    (hz : z ∈ transversals R S) {Q : Finset Vertex35} (hq : Q ⊆ S)
    (hsize : Q.card = 2) (hd : Disjoint (label R S z) Q) :
    ∃! w, w ∈ fiber R S Q ∧ linked (fun l p => R p l) z w := by
  have sub : Q ⊆ colors R S z := by
    intro b hb
    by_contra miss
    exact Finset.disjoint_left.mp hd (mem_sdiff.mpr ⟨hq hb, miss⟩) hb
  have one : (colors R S z \ Q).card = 1 := by
    rw [card_sdiff_of_subset sub, colors_card h hs hz, hsize]
  obtain ⟨a, ha⟩ := card_eq_one.mp one
  have hm : a ∈ colors R S z \ Q := by rw [ha, mem_singleton]
  obtain ⟨hac, han⟩ := mem_sdiff.mp hm
  have hsa := (mem_filter.mp hac).1
  have eq : Q = (colors R S z).erase a := by
    apply Finset.eq_of_subset_of_card_le
    · intro b hb
      exact mem_erase.mpr ⟨fun he => han (he ▸ hb), sub hb⟩
    · exact le_of_eq (by rw [card_erase_of_mem hac, colors_card h hs hz, hsize])
  obtain ⟨x, hx, hxz⟩ := mem_biUnion.mp (mem_filter.mp hac).2
  have one' : ((through R S x).erase z).card = 1 := by
    rw [card_erase_of_mem hxz, through_card h hs hsa hx]
  obtain ⟨w, hw⟩ := card_eq_one.mp one'
  have hmw : w ∈ (through R S x).erase z := by rw [hw, mem_singleton]
  obtain ⟨hwz, hxw⟩ := mem_erase.mp hmw
  have hwq := (partner_label h hs hsa hx hxz hxw hwz.symm).trans eq.symm
  refine ⟨w, ⟨mem_filter.mpr ⟨(through_iff.mp hxw).2, hwq⟩, hwz.symm,
    x, (through_iff.mp hxz).1, (through_iff.mp hxw).1⟩, ?_⟩
  rintro u ⟨hu, hzu, y, hyz, hyu⟩
  obtain ⟨hut, huq⟩ := mem_filter.mp hu
  obtain ⟨b, hb, hy⟩ := incident_group h hs hz hyz
  have hbc := color_of_incident hb hy (through_iff.mpr ⟨hyz, hz⟩)
  have hbq : b ∉ Q := by
    rw [← huq]
    intro hmem
    exact (mem_sdiff.mp hmem).2 (color_of_incident hb hy (through_iff.mpr ⟨hyu, hut⟩))
  have hba : b ∈ colors R S z \ Q := mem_sdiff.mpr ⟨hbc, hbq⟩
  rw [ha, mem_singleton] at hba
  subst b
  have hyx := transversal_group_unique h hsa hz hy hx hyz (through_iff.mp hxz).1
  subst y
  have umem : u ∈ (through R S x).erase z :=
    mem_erase.mpr ⟨hzu.symm, through_iff.mpr ⟨hyu, hut⟩⟩
  rwa [hw, mem_singleton] at umem

end Cage70.Petersen

#print axioms Cage70.Petersen.through_card
#print axioms Cage70.Petersen.hits_card
#print axioms Cage70.Petersen.hits_inter_card
#print axioms Cage70.Petersen.omitting_card
#print axioms Cage70.Petersen.colors_card
#print axioms Cage70.Petersen.fiber_card
#print axioms Cage70.Petersen.partner_label
#print axioms Cage70.Petersen.projected_disjoint
#print axioms Cage70.Petersen.unique_lift
