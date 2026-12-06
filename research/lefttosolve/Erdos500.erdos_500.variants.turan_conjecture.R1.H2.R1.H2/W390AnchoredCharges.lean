import W390AnchoredWitness

/-! Every clean repair of the nine-vertex graph must change a triple on four
light vertices and another triple with exactly one heavy vertex. A three-edit
repair realizes both charges and the two-heavy charge. -/

namespace W390AnchoredCharges

open W390AnchoredWitness

private abbrev value (G : Graph) (a b c : Vertex) : ℕ :=
  (W390FaceLaw.bit G a b c : ℕ)

set_option maxRecDepth 16384 in
private theorem fixed_at (H : Graph) (j : ℕ)
    (none : ¬ ∃ t ∈ (witness \ H) ∪ (H \ witness), (t ∩ heavy).card = j)
    (a b c : Vertex) (h : (triple a b c ∩ heavy).card = j) :
    value H a b c = value witness a b c := by
  have hn : triple a b c ∉ (witness \ H) ∪ (H \ witness) :=
    fun ht => none ⟨triple a b c, ht, h⟩
  have same : triple a b c ∈ H ↔ triple a b c ∈ witness := by
    simp only [Finset.mem_union, Finset.mem_sdiff, not_or] at hn
    tauto
  change (if triple a b c ∈ H then (1 : Fin 2) else 0).val =
    (if triple a b c ∈ witness then (1 : Fin 2) else 0).val
  simp only [same]

private theorem law_of_clean (H : Graph) (hH : H ⊆ Finset.univ.powersetCard 3)
    (hc : W390Structure.Clean H) : W390LinkVC.CleanLaw (W390FaceLaw.bit H) :=
  W390FaceLaw.law_of_clean_samples H hH Finset.univ
    ((W390Clone.cleanOn_univ_iff H hH).2 hc) (fun v : Vertex => v) Finset.mem_univ

private theorem inner_conflict {H : Graph} (law : W390LinkVC.CleanLaw (W390FaceLaw.bit H))
    (h012 : value H 0 1 2 = 1) (h013 : value H 0 1 3 = 0)
    (h023 : value H 0 2 3 = 0) (h123 : value H 1 2 3 = 0) : False := by
  apply (law 0 1 2 3).1
  change value H 0 1 2 + value H 0 1 3 + value H 0 2 3 + value H 1 2 3 = 1
  rw [h012, h013, h023, h123]

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem zero_heavy_edit (H : Graph) (hH : H ⊆ Finset.univ.powersetCard 3)
    (hc : W390Structure.Clean H) :
    ∃ t ∈ (witness \ H) ∪ (H \ witness), (t ∩ heavy).card = 0 := by
  by_contra none
  have fixed := fixed_at H 0 none
  exact inner_conflict (law_of_clean H hH hc)
    ((fixed 0 1 2 (by decide)).trans (by decide +kernel))
    ((fixed 0 1 3 (by decide)).trans (by decide +kernel))
    ((fixed 0 2 3 (by decide)).trans (by decide +kernel))
    ((fixed 1 2 3 (by decide)).trans (by decide +kernel))

theorem one_heavy_edit (H : Graph) (hH : H ⊆ Finset.univ.powersetCard 3)
    (hc : W390Structure.Clean H) :
    ∃ t ∈ (witness \ H) ∪ (H \ witness), (t ∩ heavy).card = 1 := by
  by_contra none
  have fixed := fixed_at H 1 none
  have law := law_of_clean H hH hc
  have h014 : value H 0 1 4 = 1 := (fixed 0 1 4 (by decide)).trans (by decide +kernel)
  have h016 : value H 0 1 6 = 0 := (fixed 0 1 6 (by decide)).trans (by decide +kernel)
  have h024 : value H 0 2 4 = 1 := (fixed 0 2 4 (by decide)).trans (by decide +kernel)
  have h026 : value H 0 2 6 = 0 := (fixed 0 2 6 (by decide)).trans (by decide +kernel)
  have h034 : value H 0 3 4 = 1 := (fixed 0 3 4 (by decide)).trans (by decide +kernel)
  have h125 : value H 1 2 5 = 0 := (fixed 1 2 5 (by decide)).trans (by decide +kernel)
  have h126 : value H 1 2 6 = 1 := (fixed 1 2 6 (by decide)).trans (by decide +kernel)
  have h134 : value H 1 3 4 = 1 := (fixed 1 3 4 (by decide)).trans (by decide +kernel)
  have h135 : value H 1 3 5 = 0 := (fixed 1 3 5 (by decide)).trans (by decide +kernel)
  have h234 : value H 2 3 4 = 1 := (fixed 2 3 4 (by decide)).trans (by decide +kernel)
  have h235 : value H 2 3 5 = 0 := (fixed 2 3 5 (by decide)).trans (by decide +kernel)
  have h012 : value H 0 1 2 = 1 := by
    have hl := (law 0 1 2 6).1
    change value H 0 1 2 + value H 0 1 6 + value H 0 2 6 + value H 1 2 6 ≠ 1 at hl
    rw [h016, h026, h126] at hl
    have hb : value H 0 1 2 < 2 := (W390FaceLaw.bit H 0 1 2).isLt
    omega
  have h013 : value H 0 1 3 = 0 := by
    have hl := (law 0 1 3 4).2
    change value H 0 1 3 + value H 0 1 4 + value H 0 3 4 + value H 1 3 4 ≠ 4 at hl
    rw [h014, h034, h134] at hl
    have hb : value H 0 1 3 < 2 := (W390FaceLaw.bit H 0 1 3).isLt
    omega
  have h023 : value H 0 2 3 = 0 := by
    have hl := (law 0 2 3 4).2
    change value H 0 2 3 + value H 0 2 4 + value H 0 3 4 + value H 2 3 4 ≠ 4 at hl
    rw [h024, h034, h234] at hl
    have hb : value H 0 2 3 < 2 := (W390FaceLaw.bit H 0 2 3).isLt
    omega
  have h123 : value H 1 2 3 = 0 := by
    have hl := (law 1 2 3 5).1
    change value H 1 2 3 + value H 1 2 5 + value H 1 3 5 + value H 2 3 5 ≠ 1 at hl
    rw [h125, h135, h235] at hl
    have hb : value H 1 2 3 < 2 := (W390FaceLaw.bit H 1 2 3).isLt
    omega
  exact inner_conflict law h012 h013 h023 h123

/-- Remove 012 and 126 and insert 168. -/
def repair : Graph :=
  insert (triple 1 6 8) ((witness.erase (triple 0 1 2)).erase (triple 1 2 6))

theorem repair_uniform : repair ⊆ Finset.univ.powersetCard 3 := by decide +kernel

theorem repair_edits : (witness \ repair) ∪ (repair \ witness) =
    {triple 0 1 2, triple 1 2 6, triple 1 6 8} := by decide +kernel

private def completeFours : Finset (Finset Vertex) :=
  (Finset.univ.powersetCard 4).filter (fun T => T.powersetCard 3 ⊆ repair)

theorem repair_clean : W390Structure.Clean repair := by
  constructor
  · rintro ⟨S, hS, all⟩
    have present : S ∈ completeFours := Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩, all⟩
    have empty : completeFours = ∅ := by decide +kernel
    rw [empty] at present
    exact Finset.notMem_empty _ present
  · intro S hs hone
    have present : S ∈ W390.singleFour repair := W390.mem_singleFour.mpr ⟨hs, hone⟩
    have empty : W390.singleFour repair = ∅ := by decide +kernel
    rw [empty] at present
    exact Finset.notMem_empty _ present

end W390AnchoredCharges
