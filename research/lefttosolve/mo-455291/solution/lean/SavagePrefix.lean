import SavageReflection

namespace SavageGoProof

open OMA.S_mo_455291

variable {w h : ℕ}

/-- Every partial coloring of a live target remains live. A partial group with
no current liberty is already closed under every final friendly neighbor. -/
theorem bounded_partial {B W b u : Stones w h}
    (hd : Disjoint B W) (hb : b ⊆ B) (hu : u ⊆ W)
    (hl : bounded B (Finset.univ \ (B ∪ W)) = ∅) :
    bounded b (Finset.univ \ (b ∪ u)) = ∅ := by
  classical
  apply le_antisymm ?_ (Finset.empty_subset _)
  intro p hp
  obtain ⟨hpb, hdead⟩ := Finset.mem_filter.mp hp
  have closed : ∀ q ∈ groupAt b p, ∀ r ∈ B, adjacent q r → r ∈ groupAt b p := by
    intro q hq r hr ha
    by_cases h' : r ∈ b
    · exact groupAt_closed hpb hq h' ha
    · have hru : r ∉ u := fun hru => Finset.disjoint_left.mp hd hr (hu hru)
      have hfree : r ∈ Finset.univ \ (b ∪ u) := by simp [h', hru]
      exact False.elim (hdead ⟨q, hq, r, hfree, ha⟩)
  have incl : groupAt B p ⊆ groupAt b p :=
    groupAt_subset_of_closed (groupAt_self p) closed
  have hf : p ∈ bounded B (Finset.univ \ (B ∪ W)) := by
    apply Finset.mem_filter.mpr
    refine ⟨hb hpb, ?_⟩
    rintro ⟨q, hq, r, hr, ha⟩
    have hr' : r ∈ Finset.univ \ (b ∪ u) := by
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      intro hi
      exact (Finset.mem_sdiff.mp hr).2 (Finset.union_subset_union hb hu hi)
    exact hdead ⟨q, incl hq, r, hr', ha⟩
  simpa [hl] using hf

private theorem singletonPlays (s : Position w h) (p : Point w h)
    (hf : p ∈ free s) (ha : s.allowance = 1) (hc : captured s {p} = ∅)
    (hl : bounded (own s ∪ {p}) (free s \ {p}) = ∅) : plays s {p} := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, Or.inl hc⟩
  · simpa using hf
  · simp [ha]
  · simpa [hc] using hl
  · intro m hm
    simpa [ha] using hm.2.1

private theorem blackSingle {b u : Stones w h} {p : Point w h}
    (hpb : p ∉ b) (hpu : p ∉ u)
    (hb : bounded (insert p b) (Finset.univ \ (insert p b ∪ u)) = ∅)
    (hu : bounded u (Finset.univ \ (insert p b ∪ u)) = ∅) :
    step (⟨b, u, true, 1⟩ : Position w h) ⟨insert p b, u, false, 1⟩ := by
  let s : Position w h := ⟨b, u, true, 1⟩
  have hh : free s \ {p} = Finset.univ \ (insert p b ∪ u) := by
    ext x
    simp only [free, s, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    tauto
  have hc : captured s {p} = ∅ := by
    change bounded u (free s \ {p}) = ∅
    rwa [hh]
  refine ⟨{p}, singletonPlays s p ?_ rfl hc ?_, ?_⟩
  · simp [free, s, hpb, hpu]
  · rw [hh]
    simpa [own, s, Finset.union_comm] using hb
  · simp [afterMove, hc, s, Finset.union_comm]

private theorem whiteSingle {b u : Stones w h} {p : Point w h}
    (hpb : p ∉ b) (hpu : p ∉ u)
    (hb : bounded b (Finset.univ \ (b ∪ insert p u)) = ∅)
    (hu : bounded (insert p u) (Finset.univ \ (b ∪ insert p u)) = ∅) :
    step (⟨b, u, false, 1⟩ : Position w h) ⟨b, insert p u, true, 1⟩ := by
  let s : Position w h := ⟨b, u, false, 1⟩
  have hh : free s \ {p} = Finset.univ \ (b ∪ insert p u) := by
    ext x
    simp only [free, s, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    tauto
  have hc : captured s {p} = ∅ := by
    change bounded b (free s \ {p}) = ∅
    rwa [hh]
  refine ⟨{p}, singletonPlays s p ?_ rfl hc ?_, ?_⟩
  · simp [free, s, hpb, hpu]
  · rw [hh]
    simpa [own, s, Finset.union_comm] using hu
  · simp [afterMove, hc, s, Finset.union_comm]

/-- A disjoint, balanced live coloring is reachable from an empty board by
alternating full one-stone turns, each making no capture. -/
theorem reachBalancedLive (B W : Stones w h) (hd : Disjoint B W)
    (hn : B.card = W.card)
    (hb : bounded B (Finset.univ \ (B ∪ W)) = ∅)
    (hw : bounded W (Finset.univ \ (B ∪ W)) = ∅) :
    Relation.ReflTransGen step (start w h) (⟨B, W, true, 1⟩ : Position w h) := by
  classical
  have live {b u : Stones w h} (hb' : b ⊆ B) (hu' : u ⊆ W) :
      bounded b (Finset.univ \ (b ∪ u)) = ∅ ∧
      bounded u (Finset.univ \ (b ∪ u)) = ∅ := by
    refine ⟨bounded_partial hd hb' hu' hb, ?_⟩
    have hw' : bounded W (Finset.univ \ (W ∪ B)) = ∅ := by
      simpa [Finset.union_comm] using hw
    simpa [Finset.union_comm] using bounded_partial hd.symm hu' hb' hw'
  have all (b : Stones w h) : ∀ u : Stones w h, b ⊆ B → u ⊆ W →
      b.card = u.card →
      Relation.ReflTransGen step (start w h) (⟨b, u, true, 1⟩ : Position w h) := by
    induction b using Finset.induction_on with
    | empty =>
      intro u _ _ heq
      have hz : u.card = 0 := by simpa using heq.symm
      have := Finset.card_eq_zero.mp hz
      subst u
      exact Relation.ReflTransGen.refl
    | @insert x b hxb ih =>
      intro u hxB huW heq
      have hnon : u.Nonempty := Finset.card_pos.mp (by
        rw [← heq, Finset.card_insert_of_notMem hxb]
        omega)
      obtain ⟨y, hy⟩ := hnon
      let v := u.erase y
      have hvu : v ⊆ u := Finset.erase_subset _ _
      have hbx : b ⊆ B := fun z hz => hxB (Finset.mem_insert_of_mem hz)
      have hvW : v ⊆ W := fun z hz => huW (hvu hz)
      have hvcard : b.card = v.card := by
        rw [Finset.card_insert_of_notMem hxb] at heq
        dsimp [v]
        rw [Finset.card_erase_of_mem hy]
        omega
      have prefixPath := ih v hbx hvW hvcard
      have hx : x ∈ B := hxB (Finset.mem_insert_self _ _)
      have hxv : x ∉ v := fun hxv => Finset.disjoint_left.mp hd hx (hvW hxv)
      have hxLive := live hxB hvW
      have first := blackSingle hxb hxv hxLive.1 hxLive.2
      have hyB : y ∉ insert x b := fun hyb => Finset.disjoint_left.mp hd (hxB hyb) (huW hy)
      have hyv : y ∉ v := by simp [v]
      have hyu : insert y v = u := Finset.insert_erase hy
      have ht := live hxB huW
      have second : step (⟨insert x b, v, false, 1⟩ : Position w h)
          ⟨insert x b, u, true, 1⟩ := by
        rw [← hyu]
        apply whiteSingle hyB hyv
        · simpa only [hyu] using ht.1
        · simpa only [hyu] using ht.2
      exact (prefixPath.tail first).tail second
  exact all B W (fun _ h => h) (fun _ h => h) hn

end SavageGoProof
