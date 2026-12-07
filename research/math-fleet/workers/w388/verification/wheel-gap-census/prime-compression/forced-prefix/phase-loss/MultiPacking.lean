import FirstCollision
import Mathlib.Data.Finset.Card

/-! An exact matching certificate for completing any finite collection of
residue rows. A spent row owns at least two distinct actual survivor sites.
Unowned sites can then use one fresh unused row each. -/
namespace WheelPrefix

structure MultiPacking (S R : Finset ℕ) where
  rows : Finset ℕ
  sites : Finset ℕ
  rows_sub : rows ⊆ R
  sites_sub : sites ⊆ S
  owner : ℕ → ℕ
  residue : ℕ → ℕ
  owning : ∀ n ∈ sites, owner n ∈ rows
  congruent : ∀ n ∈ sites, n ≡ residue (owner n) [MOD owner n]
  multiple : ∀ p ∈ rows, ∃ i ∈ sites, ∃ j ∈ sites,
    i ≠ j ∧ owner i = p ∧ owner j = p

/-- A completed assignment yields disjoint multiply occupied rows. The other
sites inject into the other rows, including when the completion has no collision. -/
theorem extract_multi_packing {S R : Finset ℕ} (done : AssignedRows S R) :
    ∃ P : MultiPacking S R, (S \ P.sites).card ≤ (R \ P.rows).card := by
  classical
  obtain ⟨a,cover⟩ := done
  let own (n : ℕ) : ℕ := if h : n ∈ S then (cover n h).choose else 0
  have spec (n : ℕ) (hn : n ∈ S) : own n ∈ R ∧ n ≡ a (own n) [MOD own n] := by
    simpa only [own,dif_pos hn] using (cover n hn).choose_spec
  let repeated (p : ℕ) := ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ own i = p ∧ own j = p
  let T := R.filter repeated
  let U := S.filter (fun n => own n ∈ T)
  have has (n : ℕ) (hn : n ∈ S) (ht : own n ∈ T) : n ∈ U :=
    Finset.mem_filter.mpr ⟨hn,ht⟩
  have inside (n : ℕ) (hn : n ∈ U) : n ∈ S ∧ own n ∈ T :=
    Finset.mem_filter.mp hn
  have outside (n : ℕ) (hn : n ∈ S \ U) : own n ∈ R \ T := by
    obtain ⟨hs,hu⟩ := Finset.mem_sdiff.mp hn
    exact Finset.mem_sdiff.mpr ⟨(spec n hs).1,fun ht => hu (has n hs ht)⟩
  let P : MultiPacking S R := {
    rows := T
    sites := U
    rows_sub := fun _ h => (Finset.mem_filter.mp h).1
    sites_sub := fun n h => (inside n h).1
    owner := own
    residue := a
    owning := fun n h => (inside n h).2
    congruent := fun n h => (spec n (inside n h).1).2
    multiple := by
      intro p hp
      obtain ⟨i,hi,j,hj,ne,ei,ej⟩ := (Finset.mem_filter.mp hp).2
      exact ⟨i,has i hi (ei.symm ▸ hp),j,has j hj (ej.symm ▸ hp),ne,ei,ej⟩ }
  refine ⟨P,Finset.card_le_card_of_injOn own (fun n hn => outside n hn) ?_⟩
  intro i hi j hj same
  by_contra different
  have hiS := (Finset.mem_sdiff.mp hi).1
  have hjS := (Finset.mem_sdiff.mp hj).1
  have twice : own i ∈ T := Finset.mem_filter.mpr
    ⟨(spec i hiS).1,⟨i,hiS,j,hjS,different,rfl,same.symm⟩⟩
  exact (Finset.mem_sdiff.mp hi).2 (has i hiS twice)

/-- Use each packed row once and inject the leftover sites into unused rows. -/
theorem assign_of_multi_packing {S R : Finset ℕ} (P : MultiPacking S R)
    (enough : (S \ P.sites).card ≤ (R \ P.rows).card) : AssignedRows S R := by
  classical
  obtain ⟨b,leftover⟩ := one_row_each enough
  refine ⟨fun p => if p ∈ P.rows then P.residue p else b p,?_⟩
  intro n hn
  by_cases packed : n ∈ P.sites
  · have used := P.owning n packed
    exact ⟨P.owner n,P.rows_sub used,by simpa only [if_pos used] using P.congruent n packed⟩
  · obtain ⟨p,hp,hit⟩ := leftover n (Finset.mem_sdiff.mpr ⟨hn,packed⟩)
    obtain ⟨hr,unused⟩ := Finset.mem_sdiff.mp hp
    exact ⟨p,hr,by simpa only [if_neg unused] using hit⟩

/-- Integer incidence balance, written additively to cover every cardinality. -/
theorem assigned_iff_packing_budget {S R : Finset ℕ} :
    AssignedRows S R ↔
      ∃ P : MultiPacking S R, S.card + P.rows.card ≤ R.card + P.sites.card := by
  constructor
  · intro done
    obtain ⟨P,remaining⟩ := extract_multi_packing done
    refine ⟨P,?_⟩
    rw [Finset.card_sdiff_of_subset P.sites_sub,Finset.card_sdiff_of_subset P.rows_sub] at remaining
    have sites := Finset.card_le_card P.sites_sub
    have rows := Finset.card_le_card P.rows_sub
    omega
  · rintro ⟨P,budget⟩
    apply assign_of_multi_packing P
    rw [Finset.card_sdiff_of_subset P.sites_sub,Finset.card_sdiff_of_subset P.rows_sub]
    have sites := Finset.card_le_card P.sites_sub
    have rows := Finset.card_le_card P.rows_sub
    omega

/-- Exact survivor-packing condition for the genuine prescribed prefix. -/
theorem phase_iff_packing_budget {u x H : ℕ} (ux : u ≤ x) (b : ℕ → ℕ) :
    PhaseCover u x H b ↔ ∃ P : MultiPacking (WheelAdmissible.residual b u 0 H) (laterRows u x),
      (WheelAdmissible.residual b u 0 H).card + P.rows.card ≤ (laterRows u x).card + P.sites.card :=
  (phase_iff_assigned ux b).trans assigned_iff_packing_budget

#print axioms extract_multi_packing
#print axioms assign_of_multi_packing
#print axioms assigned_iff_packing_budget
#print axioms phase_iff_packing_budget
end WheelPrefix
