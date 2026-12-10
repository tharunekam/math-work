import ClassifierDistantDomains

/-!
# The geometry of a five-point distant clique

This reduction is conditional on the existence of one distant clique. It
does not assume that every component of the distant relation is complete.
-/

namespace Cage70.Petersen

open Finset Erdos64Cage35 Cage70.PartialHall
open private linked_symm' linked_card' from ClassifierHallGeometry

/-- Five centers, each pair outside the other's incidence radius-four ball. -/
structure Five (R : Matrix35) (S : Finset Vertex35) : Prop where
  size : S.card = 5
  far : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → y ∈ outside R x

def groupAt (R : Matrix35) (a : Vertex35) : Finset Vertex35 :=
  univ.filter (fun x => linked R a x)

def pencil (R : Matrix35) (x : Vertex35) : Finset Vertex35 :=
  univ.filter (fun z => R x z = true)

def transversals (R : Matrix35) (S : Finset Vertex35) : Finset Vertex35 :=
  (S.biUnion (pencil R))ᶜ

variable {R : Matrix35} {S : Finset Vertex35}

theorem group_card (h : ValidInc 35 R) (a : Vertex35) :
    (groupAt R a).card = 6 := linked_card' h a

theorem center_outside (h : ValidInc 35 R) (hs : Five R S)
    {a : Vertex35} (ha : a ∈ S) : outside R a = S.erase a := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    exact hs.far a ha x (mem_erase.mp hx).2 (mem_erase.mp hx).1.symm
  · rw [outside_card h, card_erase_of_mem ha, hs.size]

theorem group_not_center (hs : Five R S) {a x : Vertex35}
    (ha : a ∈ S) (hx : x ∈ groupAt R a) : x ∉ S := by
  intro hxS
  have hax : linked R a x := (mem_filter.mp hx).2
  exact (mem_compl.mp (hs.far a ha x hxS hax.1))
    (mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inl hax)⟩)

theorem groups_disjoint (hs : Five R S) :
    (S : Set Vertex35).PairwiseDisjoint (groupAt R) := by
  intro a ha b hb hab
  apply Finset.disjoint_left.mpr
  intro x hxa hxb
  have hax : linked R a x := (mem_filter.mp hxa).2
  have hxb' : linked R x b := linked_symm' (mem_filter.mp hxb).2
  exact (mem_compl.mp (hs.far a ha b hb hab))
    (mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inr ⟨x, hax, hxb'⟩)⟩)

/-- The five neighborhoods partition the thirty noncentral points. -/
theorem group_partition (h : ValidInc 35 R) (hs : Five R S) :
    S.biUnion (groupAt R) = Sᶜ := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx
    exact mem_compl.mpr (group_not_center hs ha hxa)
  · rw [Finset.card_compl, Fintype.card_fin, hs.size, card_biUnion (groups_disjoint hs)]
    have total : (∑ a ∈ S, (groupAt R a).card) = 30 := by
      calc
        _ = ∑ _a ∈ S, 6 := by
          apply Finset.sum_congr rfl
          intro a _
          exact group_card h a
        _ = 30 := by rw [Finset.sum_const, smul_eq_mul, hs.size]
    rw [total]

/-- Between distinct groups every point has exactly one neighbor. The
existence uses the full distant row of the target center; uniqueness
uses square-freeness, independently of the choice of centers. -/
theorem unique_cross_neighbor (h : ValidInc 35 R) (hs : Five R S)
    {a b x : Vertex35} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hx : x ∈ groupAt R a) :
    ∃! y, y ∈ groupAt R b ∧ linked R x y := by
  have nx := group_not_center hs ha hx
  have nb : b ≠ x := fun eq => nx (eq ▸ hb)
  have notB : x ∉ groupAt R b :=
    fun hxb => Finset.disjoint_left.mp (groups_disjoint hs ha hb hab) hx hxb
  have notFar : x ∉ outside R b := by
    rw [center_outside h hs hb]
    exact fun hmem => nx (mem_erase.mp hmem).2
  have reached : x ∈ fourBall R b := by
    by_contra missing
    exact notFar (mem_compl.mpr missing)
  rcases (mem_filter.mp reached).2 with he | hl | ⟨y, hby, hyx⟩
  · exact (nb he.symm).elim
  · exact (notB (mem_filter.mpr ⟨mem_univ _, hl⟩)).elim
  · have hxy := linked_symm' hyx
    refine ⟨y, ⟨mem_filter.mpr ⟨mem_univ _, hby⟩, hxy⟩, ?_⟩
    intro z hz
    exact h.sq b x z y nb (mem_filter.mp hz.1).2 hz.2 hby hxy

theorem center_pencils_disjoint (hs : Five R S) :
    (S : Set Vertex35).PairwiseDisjoint (pencil R) := by
  intro a ha b hb hab
  apply Finset.disjoint_left.mpr
  intro z hza hzb
  have link : linked R a b := ⟨hab, z, (mem_filter.mp hza).2, (mem_filter.mp hzb).2⟩
  exact group_not_center hs ha (mem_filter.mpr ⟨mem_univ _, link⟩) hb

theorem transversal_count (h : ValidInc 35 R) (hs : Five R S) :
    (transversals R S).card = 20 := by
  have stars : (S.biUnion (pencil R)).card = 15 := by
    rw [card_biUnion (center_pencils_disjoint hs)]
    calc
      _ = ∑ _a ∈ S, 3 := by
        apply Finset.sum_congr rfl
        intro a _
        exact h.rows a
      _ = 15 := by rw [Finset.sum_const, smul_eq_mul, hs.size]
  rw [transversals, card_compl, Fintype.card_fin, stars]

theorem transversal_not_center {a z : Vertex35} (ha : a ∈ S)
    (hz : z ∈ transversals R S) (haz : R a z = true) : False :=
  (mem_compl.mp hz) (mem_biUnion.mpr
    ⟨a, ha, mem_filter.mpr ⟨mem_univ _, haz⟩⟩)

/-- A transversal meets each of the five groups in at most one point. -/
theorem transversal_group_unique (h : ValidInc 35 R)
    {a x y z : Vertex35} (ha : a ∈ S) (hz : z ∈ transversals R S)
    (hx : x ∈ groupAt R a) (hy : y ∈ groupAt R a)
    (hxz : R x z = true) (hyz : R y z = true) : x = y := by
  by_contra hxy
  obtain ⟨hax, l, hal, hxl⟩ := (mem_filter.mp hx).2
  obtain ⟨hay, m, ham, hym⟩ := (mem_filter.mp hy).2
  exact h.no_6cycle hxy hax.symm hay.symm (a := z) (b := m) (c := l)
    (by
      intro eq
      subst m
      exact transversal_not_center ha hz ham)
    hxz hyz hym ham hal hxl

end Cage70.Petersen

#print axioms Cage70.Petersen.center_outside
#print axioms Cage70.Petersen.group_partition
#print axioms Cage70.Petersen.unique_cross_neighbor
#print axioms Cage70.Petersen.transversal_count
#print axioms Cage70.Petersen.transversal_group_unique
