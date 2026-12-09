import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Union

/-! Pulling an explicit coloring of a canonical block family back to a finite linear space. -/
namespace E19Certificate

abbrev Point := Fin 13
abbrev Block := Finset Point
abbrev Family := Finset Block

def large (L : Family) : Family := L.filter fun b => 3 ≤ b.card

/-- Add every two-point block that is not covered by a large line. -/
def completion (S : Family) : Family :=
  S ∪ Finset.univ.filter (fun b : Block => b.card = 2 ∧ ∀ a ∈ S, ¬ b ⊆ a)

private theorem mem_large {L : Family} {a : Block} :
    a ∈ large L ↔ a ∈ L ∧ 3 ≤ a.card := Finset.mem_filter

private theorem clash {L : Family}
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {a b : Block} (ha : a ∈ L) (hb : b ∈ L) (two : a.card = 2)
    (big : 3 ≤ b.card) : ¬ a ⊆ b := by
  intro sub
  have ne : a ≠ b := by
    intro eq
    rw [eq] at two
    omega
  have bound := linear a ha b hb ne
  rw [Finset.inter_eq_left.mpr sub,two] at bound
  omega

theorem completion_large {L : Family}
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (cover : ∀ i j : Point, i ≠ j → ∃ b ∈ L, i ∈ b ∧ j ∈ b) :
    completion (large L) = L := by
  classical
  ext a
  constructor
  · intro ha
    rcases Finset.mem_union.mp ha with h | h
    · exact (mem_large.mp h).1
    obtain ⟨two,free⟩ := (Finset.mem_filter.mp h).2
    obtain ⟨i,j,ne,eq⟩ := Finset.card_eq_two.mp two
    obtain ⟨b,hb,hi,hj⟩ := cover i j ne
    have sub : a ⊆ b := by
      rw [eq]
      exact Finset.insert_subset_iff.mpr ⟨hi,Finset.singleton_subset_iff.mpr hj⟩
    by_cases big : 3 ≤ b.card
    · exact False.elim (free b (mem_large.mpr ⟨hb,big⟩) sub)
    · have same : a = b := Finset.eq_of_subset_of_card_le sub (by omega)
      exact same.symm ▸ hb
  · intro ha
    by_cases big : 3 ≤ a.card
    · exact Finset.mem_union_left _ (mem_large.mpr ⟨ha,big⟩)
    · have lo := minimum a ha
      have two : a.card = 2 := by omega
      apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,two,fun b hb =>
        clash linear ha (mem_large.mp hb).1 two (mem_large.mp hb).2⟩

private theorem reflects_subset (e : Point ↪ Point) {a b : Block}
    (h : a.map e ⊆ b.map e) : a ⊆ b := by
  intro v hv
  have image : e v ∈ b.map e := h (Finset.mem_map.mpr ⟨v,hv,rfl⟩)
  obtain ⟨w,hw,eq⟩ := Finset.mem_map.mp image
  exact e.injective eq ▸ hw

theorem mapped_mem (e : Point ↪ Point) {L S : Family}
    (form : (large L).image (fun b => b.map e) = S)
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {a : Block} (ha : a ∈ L) : a.map e ∈ completion S := by
  classical
  subst S
  by_cases big : 3 ≤ a.card
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a,mem_large.mpr ⟨ha,big⟩,rfl⟩)
  · have lo := minimum a ha
    have two : a.card = 2 := by omega
    apply Finset.mem_union_right
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩
    · simpa using two
    · intro u hu sub
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
      exact clash linear ha (mem_large.mp hv).1 two (mem_large.mp hv).2 (reflects_subset e sub)

def decode (mask : ℕ) : Block := Finset.univ.filter fun v : Point => mask.testBit v.val

/-- Coverage is tested only on the supplied large lines and at most 78 unordered pairs. -/
theorem cover_completion {k : ℕ} {S : Family} (rows : Finset (ℕ × Fin k))
    (big : ∀ b ∈ S, ∃ t ∈ rows, decode t.1 = b)
    (pairs : ∀ i j : Point, i < j → (∀ a ∈ S, ¬ ({i,j} : Block) ⊆ a) →
      ∃ t ∈ rows, decode t.1 = {i,j}) :
    ∀ b ∈ completion S, ∃ t ∈ rows, decode t.1 = b := by
  intro b hb
  rcases Finset.mem_union.mp hb with h | h
  · exact big b h
  obtain ⟨two,free⟩ := (Finset.mem_filter.mp h).2
  obtain ⟨i,j,ne,rfl⟩ := Finset.card_eq_two.mp two
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact pairs i j lt free
  · have swap : ({j,i} : Block) = {i,j} := Finset.pair_comm _ _
    obtain ⟨t,ht,eq⟩ := pairs j i gt (by rwa [swap])
    exact ⟨t,ht,eq.trans swap⟩

/-- The table need only cover each block; the proof never assumes that masks or rows are unique. -/
theorem color_of_table {k : ℕ} (e : Point ↪ Point) {L S : Family}
    (form : (large L).image (fun b => b.map e) = S)
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (rows : Finset (ℕ × Fin k))
    (covered : ∀ b ∈ completion S, ∃ t ∈ rows, decode t.1 = b)
    (sound : ∀ t ∈ rows, ∀ u ∈ rows, t.2 = u.2 → t.1 ≠ u.1 →
      Disjoint (decode t.1) (decode u.1)) :
    ∃ c : L → Fin k, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  have rep (A : L) := covered (A.val.map e) (mapped_mem e form minimum linear A.property)
  let row (A : L) := Classical.choose (rep A)
  have spec (A : L) : row A ∈ rows ∧ decode (row A).1 = A.val.map e :=
    Classical.choose_spec (rep A)
  refine ⟨fun A => (row A).2,?_⟩
  intro A B different meet sameColor
  have differentKeys : (row A).1 ≠ (row B).1 := by
    intro eq
    have sameMap := (spec A).2.symm.trans ((congrArg decode eq).trans (spec B).2)
    exact different (Subtype.ext (le_antisymm
      (reflects_subset e sameMap.le) (reflects_subset e sameMap.ge)))
  have dis := sound _ (spec A).1 _ (spec B).1 sameColor differentKeys
  rw [(spec A).2,(spec B).2] at dis
  obtain ⟨v,hv⟩ := meet
  obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hv
  exact Finset.disjoint_left.mp dis (Finset.mem_map.mpr ⟨v,ha,rfl⟩)
    (Finset.mem_map.mpr ⟨v,hb,rfl⟩)

end E19Certificate

namespace E19FullSupport
open E19Certificate

def pencilSpokes : Family :=
  (([4099,4108,4144,4288,4864,7168] : List ℕ).map decode).toFinset

def pencilRows : Finset (ℕ × Fin 13) :=
  ([(4099,1), (4108,5), (4144,9), (4288,0), (4864,4), (7168,8), (5,2), (6,3), (9,3), (10,4), (17,4), (18,5), (20,6), (24,7), (33,5), (34,6), (36,7), (40,8), (65,6), (66,7), (68,8), (72,9), (80,10), (96,11), (129,7), (130,8), (132,9), (136,10), (144,11), (160,12), (257,8), (258,9), (260,10), (264,11), (272,12), (288,0), (320,1), (384,2), (513,9), (514,10), (516,11), (520,12), (528,0), (544,1), (576,2), (640,3), (1025,10), (1026,11), (1028,12), (1032,0), (1040,1), (1056,2), (1088,3), (1152,4), (1280,5), (1536,6), (2049,11), (2050,12), (2052,0), (2056,1), (2064,2), (2080,3), (2112,4), (2176,5), (2304,6), (2560,7)] : List (ℕ × Fin 13)).toFinset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pencilBig : ∀ b ∈ pencilSpokes, ∃ t ∈ pencilRows, decode t.1=b := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pencilPairs : ∀ i j : Point, i<j →
    (∀ a ∈ pencilSpokes, ¬({i,j} : Block) ⊆ a) → ∃ t∈pencilRows,decode t.1={i,j} := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pencilSound : ∀ t∈pencilRows,∀ u∈pencilRows,t.2=u.2 → t.1≠u.1 →
    Disjoint (decode t.1) (decode u.1) := by
  decide +kernel

theorem pencil_coloring (e : Point ↪ Point) {L : Family}
    (form : (large L).image (fun b => b.map e) = pencilSpokes)
    (minimum : ∀ a∈L,2≤a.card)
    (linear : ∀ a∈L, ∀ b∈L, a≠b → (a∩b).card≤1) :
    ∃ c : L → Fin 13, ∀ A B : L, A≠B → (A.val∩B.val).Nonempty → c A≠c B :=
  color_of_table e form minimum linear pencilRows
    (cover_completion pencilRows pencilBig pencilPairs) pencilSound

end E19FullSupport
#print axioms E19FullSupport.pencil_coloring
