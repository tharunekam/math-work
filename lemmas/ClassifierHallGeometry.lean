import Normal35

/-!
# Hall bounds for partially exposed radius-two layers

The incidence predicates and normal form are from the W878 development,
adapted from Sean McLellan (Oceanswave). This helper is independent of the
particular root, seed mask, or completion encoding.
-/

namespace Cage70.PartialHall
open Finset Erdos64Cage35

private lemma linked_symm' {n : ℕ} {R : Fin n → Fin n → Bool} {x y : Fin n}
    (h : linked R x y) : linked R y x := by
  obtain ⟨hne, a, hx, hy⟩ := h
  exact ⟨hne.symm, a, hy, hx⟩

private lemma linked_card' {n : ℕ} {R : Fin n → Fin n → Bool}
    (h : ValidInc n R) (x : Fin n) :
    (univ.filter (fun y => linked R x y)).card = 6 := by
  let ls := univ.filter (fun z => R x z = true)
  let pts : Fin n → Finset (Fin n) := fun z =>
    (univ.filter (fun a => R a z = true)).erase x
  have covers : univ.filter (fun y => linked R x y) = ls.biUnion pts := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, ls, pts, mem_erase]
    constructor
    · rintro ⟨hne, z, hxz, hyz⟩
      exact ⟨z, hxz, hne.symm, hyz⟩
    · rintro ⟨z, hxz, hne, hyz⟩
      exact ⟨hne.symm, z, hxz, hyz⟩
  have disj : (ls : Set (Fin n)).PairwiseDisjoint pts := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro y hya hyb
    have hya' := mem_erase.mp hya
    have hyb' := mem_erase.mp hyb
    exact hab (h.pair x y a b hya'.1.symm (mem_filter.mp ha).2
      (mem_filter.mp hya'.2).2 (mem_filter.mp hb).2 (mem_filter.mp hyb'.2).2)
  rw [covers, Finset.card_biUnion disj]
  calc
    ∑ z ∈ ls, (pts z).card = ∑ _z ∈ ls, 2 := by
      apply Finset.sum_congr rfl
      intro z hz
      dsimp only [pts]
      have hm : x ∈ univ.filter (fun a => R a z = true) :=
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩
      rw [Finset.card_erase_of_mem hm, h.cols z]
    _ = 6 := by
      rw [Finset.sum_const, smul_eq_mul]
      dsimp only [ls]
      rw [h.rows x]

def second {n : ℕ} (R : Fin n → Fin n → Bool) (x y : Fin n) : Finset (Fin n) :=
  univ.filter (fun z => linked R y z ∧ z ≠ x ∧ ¬ linked R x z)

theorem second_card {n : ℕ} {R : Fin n → Fin n → Bool}
    (h : ValidInc n R) {x y : Fin n} (hxy : linked R x y) :
    (second R x y).card = 4 := by
  obtain ⟨hne, a, hxa, hya⟩ := hxy
  let s := ((univ.filter (fun p => R p a = true)).erase x).erase y
  have hx : x ∈ univ.filter (fun p => R p a = true) :=
    mem_filter.mpr ⟨mem_univ _, hxa⟩
  have hy : y ∈ (univ.filter (fun p => R p a = true)).erase x :=
    mem_erase.mpr ⟨hne.symm, mem_filter.mpr ⟨mem_univ _, hya⟩⟩
  have hs : s.card = 1 := by
    dsimp [s]
    rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx, h.cols a]
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  have hw1 := mem_erase.mp hw
  have hw2 := mem_erase.mp hw1.2
  have hwa := (mem_filter.mp hw2.2).2
  have hxw : linked R x w := ⟨hw2.1.symm, a, hxa, hwa⟩
  have hyw : linked R y w := ⟨hw1.1.symm, a, hya, hwa⟩
  have hyx : linked R y x := ⟨hne.symm, a, hya, hxa⟩
  let L := univ.filter (fun z => linked R y z)
  have hxL : x ∈ L := mem_filter.mpr ⟨mem_univ _, hyx⟩
  have hwL : w ∈ L.erase x :=
    mem_erase.mpr ⟨hw2.1, mem_filter.mpr ⟨mem_univ _, hyw⟩⟩
  have eq : second R x y = (L.erase x).erase w := by
    ext z
    simp only [second, L, mem_filter, mem_univ, true_and, mem_erase]
    constructor
    · rintro ⟨hyz, hzx, hn⟩
      refine ⟨?_, hzx, hyz⟩
      intro e
      subst z
      exact hn hxw
    · rintro ⟨hzw, hzx, hyz⟩
      refine ⟨hyz, hzx, ?_⟩
      intro hxz
      exact hzw (h.sq x y z w hne hxz hyz hxw hyw)
  rw [eq, Finset.card_erase_of_mem hwL, Finset.card_erase_of_mem hxL]
  change (univ.filter (fun z => linked R y z)).card - 1 - 1 = 4
  rw [linked_card' h y]

def upperFront {n : ℕ} (U : Fin n → Fin n → Bool) (x : Fin n)
    (K : Finset (Fin n)) (y : Fin n) : Finset (Fin n) :=
  univ.filter (fun z => (z = y ∨ linked U y z) ∧ z ≠ x ∧ z ∉ K)

/-- Every subfamily of a partially marked layer requires four new points per child. -/
theorem partial_hall {n : ℕ} {R U : Fin n → Fin n → Bool}
    (h : ValidInc n R) (inc : ∀ p l, R p l = true → U p l = true)
    (x : Fin n) (K T : Finset (Fin n)) (sub : T ⊆ K)
    (known : ∀ y ∈ K, linked R x y) :
    4 * T.card ≤ (T.biUnion (upperFront U x K)).card := by
  have disj : (T : Set (Fin n)).PairwiseDisjoint (second R x) := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro z hza hzb
    have hza' := (mem_filter.mp hza).2
    have hzb' := (mem_filter.mp hzb).2
    have hax := linked_symm' (known a (sub ha))
    have hbx := linked_symm' (known b (sub hb))
    exact hza'.2.1 (h.sq a b x z hab hax hbx hza'.1 hzb'.1).symm
  have card : (T.biUnion (second R x)).card = 4 * T.card := by
    rw [Finset.card_biUnion disj]
    calc
      ∑ y ∈ T, (second R x y).card = ∑ _y ∈ T, 4 := by
        apply Finset.sum_congr rfl
        intro y hy
        exact second_card h (known y (sub hy))
      _ = 4 * T.card := by
        rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have incl : T.biUnion (second R x) ⊆ T.biUnion (upperFront U x K) := by
    intro z hz
    obtain ⟨y, hy, hzy⟩ := mem_biUnion.mp hz
    have hz' := (mem_filter.mp hzy).2
    obtain ⟨hne, l, hyl, hzl⟩ := hz'.1
    have hU : linked U y z := ⟨hne, l, inc y l hyl, inc z l hzl⟩
    have hnot : z ∉ K := fun hk => hz'.2.2 (known z hk)
    exact mem_biUnion.mpr ⟨y, hy,
      mem_filter.mpr ⟨mem_univ _, Or.inr hU, hz'.2.1, hnot⟩⟩
  rw [← card]
  exact Finset.card_le_card incl

/-- Vertices at distance at most four in the bipartite incidence graph. -/
def fourBall {n : ℕ} (U : Fin n → Fin n → Bool) (x : Fin n) : Finset (Fin n) :=
  univ.filter (fun z => z = x ∨ linked U x z ∨
    ∃ y : Fin n, linked U x y ∧ linked U y z)

/-- Any relation containing a valid incidence graph has at least 31 points in
each radius-four ball on either side of the bipartition. -/
theorem fourBall_card {n : ℕ} {R U : Fin n → Fin n → Bool}
    (h : ValidInc n R) (inc : ∀ p l, R p l = true → U p l = true)
    (x : Fin n) : 31 ≤ (fourBall U x).card := by
  let K := univ.filter (fun y => linked R x y)
  have known : ∀ y ∈ K, linked R x y := fun y hy => (mem_filter.mp hy).2
  have kc : K.card = 6 := linked_card' h x
  have xx : x ∉ K := by
    intro hx
    exact (known x hx).1 rfl
  have nc : (insert x K).card = 7 := by
    rw [card_insert_of_not_mem xx, kc]
  let F := K.biUnion (upperFront U x K)
  have fc : 24 ≤ F.card := by
    have hf := partial_hall h inc x K K (Subset.refl K) known
    rw [kc] at hf
    exact hf
  have mono : ∀ {a b : Fin n}, linked R a b → linked U a b := by
    rintro a b ⟨hne, z, ha, hb⟩
    exact ⟨hne, z, inc a z ha, inc b z hb⟩
  have disj : Disjoint (insert x K) F := by
    apply disjoint_left.mpr
    intro z hn hf
    obtain ⟨y, hy, hz⟩ := mem_biUnion.mp hf
    have hz' := (mem_filter.mp hz).2
    rcases mem_insert.mp hn with hx | hk
    · exact hz'.2.1 hx
    · exact hz'.2.2 hk
  have sub : insert x K ∪ F ⊆ fourBall U x := by
    intro z hz
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hz with hn | hf
    · rcases mem_insert.mp hn with hx | hk
      · exact Or.inl hx
      · exact Or.inr (Or.inl (mono (known z hk)))
    · obtain ⟨y, hy, hzy⟩ := mem_biUnion.mp hf
      rcases (mem_filter.mp hzy).2.1 with he | hlink
      · subst z
        exact Or.inr (Or.inl (mono (known y hy)))
      · exact Or.inr (Or.inr ⟨y, mono (known y hy), hlink⟩)
  have card := card_le_card sub
  rw [card_union_of_disjoint disj, nc] at card
  omega

end Cage70.PartialHall
#print axioms Cage70.PartialHall.partial_hall
#print axioms Cage70.PartialHall.fourBall_card
