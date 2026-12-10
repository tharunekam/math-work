import ClassifierPetersenSheets
import ClassifierPetersenMates

/-!
# Coordinates for all thirty lifted points

The fifteen Petersen edges are indexed by their missing color and their
rank within that color. Their two endpoints use exactly the orientation
and ranks of the saved mate table. A chart of the five centers transports
these finite labels to the two-sheet projection.
-/

namespace Cage70.Petersen

open Finset Erdos64Cage35 Cage70.PartialHall Cage70.PetersenMates

abbrev Chart := Color ↪ Vertex35

def firstPair : Color → Rank3 → Finset Color :=
  ![![{1,2}, {1,3}, {1,4}],
    ![{0,2}, {0,4}, {0,3}],
    ![{0,1}, {0,3}, {0,4}],
    ![{0,1}, {0,4}, {0,2}],
    ![{0,1}, {0,2}, {0,3}]]

def secondPair : Color → Rank3 → Finset Color :=
  ![![{3,4}, {2,4}, {2,3}],
    ![{3,4}, {2,3}, {2,4}],
    ![{3,4}, {1,4}, {1,3}],
    ![{2,4}, {1,2}, {1,4}],
    ![{2,3}, {1,3}, {1,2}]]

theorem first_size : ∀ a r, (firstPair a r).card = 2 := by decide +kernel
theorem second_size : ∀ a r, (secondPair a r).card = 2 := by decide +kernel

theorem pair_disjoint : ∀ a r x, x ∈ firstPair a r → x ∉ secondPair a r := by
  decide +kernel

theorem omitted_unique : ∀ a r x, x ∉ firstPair a r → x ∉ secondPair a r → x = a := by
  decide +kernel

theorem first_inj : ∀ a r s, firstPair a r = firstPair a s → r = s := by
  decide +kernel

theorem first_ne_second : ∀ a r s, firstPair a r ≠ secondPair a s := by
  decide +kernel

theorem transport_adjacent : ∀ a b, a ≠ b → ∀ r,
    firstPair a r = firstPair b (transport a b r) ∨
    firstPair a r = secondPair b (transport a b r) ∨
    secondPair a r = firstPair b (transport a b r) ∨
    secondPair a r = secondPair b (transport a b r) := by
  decide +kernel

def leftLabel (c : Chart) (a : Color) (r : Rank3) := (firstPair a r).map c

def rightLabel (c : Chart) (a : Color) (r : Rank3) := (secondPair a r).map c

variable {R : Matrix35} {S : GroupLabel} {l : SectionMap} {v : VoltageMap}
    {c : Chart} {a : Color} {r : Rank3}

theorem chart_exists (hs : Five R S) : ∃ c : Chart, univ.map c = S := by
  have hc : Fintype.card Color = Fintype.card (↥S) := by
    rw [Fintype.card_fin, Fintype.card_coe, hs.size]
  let e := Fintype.equivOfCardEq hc
  let c : Chart := ⟨fun i => (e i).val, fun _ _ h => e.injective (Subtype.ext h)⟩
  refine ⟨c, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact (e i).property
  · rw [card_map, card_univ, Fintype.card_fin, hs.size]

theorem chart_mem (hc : univ.map c = S) (i : Color) : c i ∈ S := by
  rw [← hc]
  exact mem_map.mpr ⟨i, mem_univ _, rfl⟩

theorem chart_sub (hc : univ.map c = S) (P : Finset Color) :
    P.map c ⊆ S := by
  intro x hx
  obtain ⟨a, _, rfl⟩ := mem_map.mp hx
  exact chart_mem hc a

theorem chart_inj {P Q : Finset Color} (he : P.map c = Q.map c) : P = Q := by
  ext a
  have eq : c a ∈ P.map c ↔ c a ∈ Q.map c := by rw [he]
  simpa using eq

theorem chart_adjacent (hc : univ.map c = S) (a : Color) (r : Rank3) :
    Adjacent S (leftLabel c a r) (rightLabel c a r) := by
  refine ⟨⟨chart_sub hc _, ?_⟩, ⟨chart_sub hc _, ?_⟩, ?_⟩
  · rw [leftLabel, card_map, first_size]
  · rw [rightLabel, card_map, second_size]
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    obtain ⟨j, hj, he⟩ := mem_map.mp hy
    have eq := c.injective he
    subst j
    exact pair_disjoint a r i hi hj

/-- Each noncentral point has a unique mate of the same color.
Existence uses the third point of the center line; uniqueness uses
the square condition for the center and the chosen point. -/
theorem unique_mate (h : ValidInc 35 R) {u x : Vertex35} (hx : x ∈ groupAt R u) :
    ∃! y, y ∈ groupAt R u ∧ linked R x y := by
  obtain ⟨hux, z, huz, hxz⟩ := (mem_filter.mp hx).2
  let pts := univ.filter (fun y => R y z = true)
  have hu : u ∈ pts := mem_filter.mpr ⟨mem_univ _, huz⟩
  have hxe : x ∈ pts.erase u :=
    mem_erase.mpr ⟨hux.symm, mem_filter.mpr ⟨mem_univ _, hxz⟩⟩
  have ht : pts.card = 3 := h.cols z
  have he : ((pts.erase u).erase x).card = 1 := by
    rw [card_erase_of_mem hxe, card_erase_of_mem hu, ht]
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < ((pts.erase u).erase x).card by omega)
  obtain ⟨hyx, hye⟩ := mem_erase.mp hy
  obtain ⟨hyu, hyt⟩ := mem_erase.mp hye
  have hyz := (mem_filter.mp hyt).2
  have huy : linked R u y := ⟨hyu.symm, z, huz, hyz⟩
  have hxy : linked R x y := ⟨hyx.symm, z, hxz, hyz⟩
  refine ⟨y, ⟨mem_filter.mpr ⟨mem_univ _, huy⟩, hxy⟩, ?_⟩
  intro w hw
  exact h.sq u x w y hux (mem_filter.mp hw.1).2 hw.2 huy hxy

abbrev LiftMap := Color → Rank3 → Sheet → Vertex35

/-- The two transversal lines of each lifted point. -/
def Coordinates (R : Matrix35) (c : Chart) (l : SectionMap)
    (v : VoltageMap) (p : LiftMap) : Prop :=
  ∀ a r i, R (p a r i) (l (leftLabel c a r) i) = true ∧
    R (p a r i) (l (rightLabel c a r) (i + v (leftLabel c a r) (rightLabel c a r))) = true

variable {p : LiftMap}

theorem choose_coordinates (h : ValidInc 35 R) (hc : univ.map c = S)
    (hv : Voltages R S l v) : ∃ p, Coordinates R c l v p := by
  have ex (a : Color) (r : Rank3) (i : Sheet) :=
    (lifted_point h hv (chart_adjacent hc a r) i).exists
  choose p hp using ex
  exact ⟨p, hp⟩

theorem group_of_labels (h : ValidInc 35 R) (hs : Five R S)
    (hc : univ.map c = S) (hl : Sections R S l)
    {x : Vertex35} {i j : Sheet}
    (hx : R x (l (leftLabel c a r) i) = true)
    (hy : R x (l (rightLabel c a r) j) = true) :
    x ∈ groupAt R (c a) := by
  have adj := chart_adjacent hc a r
  have hlt := section_transversal hl adj.1 i
  have hrt := section_transversal hl adj.2.1 j
  obtain ⟨u, hu, hxu⟩ := incident_group h hs hlt hx
  have hlc := color_of_incident hu hxu (through_iff.mpr ⟨hx, hlt⟩)
  have hrc := color_of_incident hu hxu (through_iff.mpr ⟨hy, hrt⟩)
  have nL : u ∉ leftLabel c a r := by
    rw [← section_label hl adj.1 i]
    exact fun hm => (mem_sdiff.mp hm).2 hlc
  have nR : u ∉ rightLabel c a r := by
    rw [← section_label hl adj.2.1 j]
    exact fun hm => (mem_sdiff.mp hm).2 hrc
  rw [← hc] at hu
  obtain ⟨b, _, rfl⟩ := mem_map.mp hu
  have he := omitted_unique a r b
    (fun hb => nL (mem_map.mpr ⟨b, hb, rfl⟩))
    (fun hb => nR (mem_map.mpr ⟨b, hb, rfl⟩))
  subst b
  exact hxu

theorem coordinate_group (h : ValidInc 35 R) (hs : Five R S)
    (hc : univ.map c = S) (hl : Sections R S l)
    (hp : Coordinates R c l v p) (a : Color) (r : Rank3) (i : Sheet) :
    p a r i ∈ groupAt R (c a) :=
  group_of_labels h hs hc hl (hp a r i).1 (hp a r i).2

theorem left_ne_right (hc : univ.map c = S) (hl : Sections R S l)
    (a : Color) (r s : Rank3) (i j : Sheet) :
    l (leftLabel c a r) i ≠ l (rightLabel c a s) j := by
  intro he
  have eq := section_label hl (chart_adjacent hc a r).1 i
  rw [he, section_label hl (chart_adjacent hc a s).2.1 j] at eq
  exact first_ne_second a r s (chart_inj eq.symm)

theorem coordinate_injective (h : ValidInc 35 R) (hs : Five R S)
    (hc : univ.map c = S) (hl : Sections R S l)
    (hp : Coordinates R c l v p) (a : Color) :
    Function.Injective (fun u : Rank3 × Sheet => p a u.1 u.2) := by
  rintro ⟨r, i⟩ ⟨s, j⟩ he
  change p a r i = p a s j at he
  let z := l (leftLabel c a r) i
  let k := i + v (leftLabel c a r) (rightLabel c a r)
  let w := l (rightLabel c a r) k
  let t := l (leftLabel c a s) j
  have hz : z ∈ through R S (p a r i) :=
    through_iff.mpr ⟨(hp a r i).1, section_transversal hl (chart_adjacent hc a r).1 i⟩
  have hw : w ∈ through R S (p a r i) :=
    through_iff.mpr ⟨(hp a r i).2, section_transversal hl (chart_adjacent hc a r).2.1 k⟩
  have ht : t ∈ through R S (p a r i) := by
    rw [he]
    exact through_iff.mpr ⟨(hp a s j).1, section_transversal hl (chart_adjacent hc a s).1 j⟩
  have exactTwo : ({z, w} : Finset Vertex35) = through R S (p a r i) := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rw [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hz
      · exact hw
    · have hpt := coordinate_group h hs hc hl hp a r i
      have ne : z ≠ w := left_ne_right hc hl a r r i k
      rw [through_card h hs (chart_mem hc a) hpt, Finset.card_pair ne]
  rw [← exactTwo, mem_insert, mem_singleton] at ht
  have eq : t = z := ht.resolve_right (left_ne_right hc hl a s r j k)
  have hte : l (leftLabel c a s) j = l (leftLabel c a r) i := eq
  have labelEq := section_label hl (chart_adjacent hc a s).1 j
  rw [hte, section_label hl (chart_adjacent hc a r).1 i] at labelEq
  have hrs := first_inj a r s (chart_inj labelEq)
  subst s
  have hji := (hl _ (chart_adjacent hc a r).1).1 hte
  subst j
  rfl

/-- Each six-point center group is exactly the three ranks on two sheets. -/
theorem coordinate_range (h : ValidInc 35 R) (hs : Five R S)
    (hc : univ.map c = S) (hl : Sections R S l)
    (hp : Coordinates R c l v p) (a : Color) :
    univ.image (fun u : Rank3 × Sheet => p a u.1 u.2) = groupAt R (c a) := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨u, _, rfl⟩ := mem_image.mp hx
    exact coordinate_group h hs hc hl hp _ _ _
  · rw [group_card h, card_image_of_injective _ (coordinate_injective h hs hc hl hp a),
      card_univ, Fintype.card_prod, Fintype.card_fin, ZMod.card]

end Cage70.Petersen

#print axioms Cage70.Petersen.chart_adjacent
#print axioms Cage70.Petersen.unique_mate
#print axioms Cage70.Petersen.transport_adjacent
#print axioms Cage70.Petersen.choose_coordinates
#print axioms Cage70.Petersen.coordinate_group
#print axioms Cage70.Petersen.coordinate_injective
#print axioms Cage70.Petersen.coordinate_range
