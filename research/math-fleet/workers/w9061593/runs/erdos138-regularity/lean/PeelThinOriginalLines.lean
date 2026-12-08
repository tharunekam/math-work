import Mathlib

namespace OMA.OriginalRectangleMass
open Finset Classical

/-- Delete a deficient nonempty line and continue on the unused line
labels. Each label pays for at most t-1 actual original sites over the
entire process. The surviving set has the stated minimum on every
nonempty line, even where removals from different directions overlap. -/
theorem peel_thin_original_lines {X I : Type*} (S : Finset X) (lines : Finset I)
    (on : I → X → Prop) (t : ℕ) :
    ∃ R : Finset X, R ⊆ S ∧ S.card ≤ R.card+lines.card*(t-1) ∧
      ∀ i ∈ lines, R.filter (on i)=∅ ∨ t ≤ (R.filter (on i)).card := by
  classical
  have solve (n : ℕ) : ∀ (F : Finset I), F.card ≤ n → ∀ U : Finset X,
      ∃ R : Finset X, R ⊆ U ∧ U.card ≤ R.card+F.card*(t-1) ∧
        ∀ i ∈ F, R.filter (on i)=∅ ∨ t ≤ (R.filter (on i)).card := by
    induction n with
    | zero =>
      intro F size U
      have eq : F=∅ := card_eq_zero.mp (by omega)
      subst F
      exact ⟨U,Subset.rfl,by simp,by simp⟩
    | succ n ih =>
      intro F size U
      by_cases ready : ∀ i ∈ F, U.filter (on i)=∅ ∨ t ≤ (U.filter (on i)).card
      · exact ⟨U,Subset.rfl,Nat.le_add_right _ _,ready⟩
      · push Not at ready
        obtain ⟨i, hi, _, short⟩ := ready
        let hit := U.filter (on i)
        let rest := U \ hit
        have sub : hit ⊆ U := filter_subset _ _
        have recovers : rest.card+hit.card=U.card := by
          rw [show rest.card=U.card-hit.card from card_sdiff_of_subset sub,Nat.sub_add_cancel (card_le_card sub)]
        have er : (F.erase i).card+1=F.card := by
          rw [card_erase_of_mem hi]
          have pos : 0 < F.card := card_pos.mpr ⟨i,hi⟩
          omega
        obtain ⟨R, keep, bound, all⟩ := ih (F.erase i) (by omega) rest
        refine ⟨R,keep.trans sdiff_subset,?_,?_⟩
        · calc
            U.card = rest.card+hit.card := recovers.symm
            _ ≤ (R.card+(F.erase i).card*(t-1))+(t-1) :=
              Nat.add_le_add bound (by change (U.filter (on i)).card ≤ t-1; omega)
            _ = R.card+F.card*(t-1) := by rw [← er]; ring
        · intro j hj
          by_cases same : j=i
          · subst j
            left
            apply eq_empty_iff_forall_notMem.mpr
            intro x hx
            have hxR := (mem_filter.mp hx).1
            have onLine := (mem_filter.mp hx).2
            obtain ⟨inU, outside⟩ := mem_sdiff.mp (keep hxR)
            exact outside (mem_filter.mpr ⟨inU,onLine⟩)
          · exact all j (mem_erase.mpr ⟨same,hj⟩)
  exact solve lines.card lines le_rfl S

/-- A strict mass surplus leaves at least one genuine point in the
minimum-line-degree core. -/
theorem nonempty_thick_original_core {X I : Type*} (S : Finset X) (lines : Finset I)
    (on : I → X → Prop) (t : ℕ) (surplus : lines.card*(t-1)<S.card) :
    ∃ R : Finset X, R.Nonempty ∧ R ⊆ S ∧
      ∀ i ∈ lines, ∀ x ∈ R, on i x → t ≤ (R.filter (on i)).card := by
  obtain ⟨R,sub,paid,thick⟩ := peel_thin_original_lines S lines on t
  refine ⟨R,card_pos.mp (by omega),sub,?_⟩
  intro i hi x hx present
  rcases thick i hi with empty | full
  · have h : x ∈ R.filter (on i) := mem_filter.mpr ⟨hx,present⟩
    rw [empty] at h
    exact False.elim (notMem_empty x h)
  · exact full

end OMA.OriginalRectangleMass
