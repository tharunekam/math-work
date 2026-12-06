import EdgeMinimal
import DisconnectedReduction
import LowClassification
import NoDefects
import NearDefect

namespace W402

open SimpleGraph

/-- Reduction of the original finite problem to connected graphs with exactly
two nonadjacent vertices of degree two. All remaining vertices have degree
at least three; the distinguished vertices need not have been genuine in the input. -/
theorem suffice_uniform_minimal
    (hard : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (a b : X),
      H.Connected → a ≠ b → ¬ H.Adj a b → H.degree a = 2 → H.degree b = 2 →
      3 ≤ Fintype.card X → Fintype.card X ≤ 21 →
      (∀ z, z ≠ a → z ≠ b → 3 ≤ H.degree z) →
      (∀ w, H.Adj a w ∨ H.Adj b w → H.degree w = 3) →
      (∀ u v, H.Adj u v → 4 ≤ H.degree u → 4 ≤ H.degree v → False) → Dyadic H)
    (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V)
    (many : 3 ≤ Fintype.card V) (cap : Fintype.card V ≤ 21) (few : M.card ≤ 2)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z ∉ M, 3 ≤ G.degree z) : Dyadic G := by
  classical
  have allN (n : ℕ) : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj]
      (D : Finset X), Fintype.card X = n → 3 ≤ Fintype.card X → Fintype.card X ≤ 21 →
      D.card ≤ 2 → (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H := by
    refine Nat.strong_induction_on n ?_
    intro k ih X _ H _ D count lo hi fewD floorH ordinaryH
    have small (Y : Type) [Fintype Y] (J : SimpleGraph Y) [DecidableRel J.Adj] (S : Finset Y)
        (size : 3 ≤ Fintype.card Y) (less : Fintype.card Y < Fintype.card X)
        (fewS : S.card ≤ 2) (minimum : ∀ z, 2 ≤ J.degree z)
        (rest : ∀ z ∉ S, 3 ≤ J.degree z) : Dyadic J :=
      ih (Fintype.card Y) (by omega) Y J S rfl size (by omega) fewS minimum rest
    have minimalCase (J : SimpleGraph X) [DecidableRel J.Adj] (a b : X) (ab : a ≠ b)
        (far : ¬ J.Adj a b) (atA : J.degree a = 2) (atB : J.degree b = 2)
        (rest : ∀ z, z ≠ a → z ≠ b → 3 ≤ J.degree z)
        (independent : ∀ u v, J.Adj u v → 4 ≤ J.degree u → 4 ≤ J.degree v → False) : Dyadic J := by
      have base (z : X) : 2 ≤ J.degree z := by
        by_cases za : z = a
        · subst z
          exact atA.ge
        by_cases zb : z = b
        · subst z
          exact atB.ge
        exact (by decide : 2 ≤ 3).trans (rest z za zb)
      by_cases conn : J.Connected
      · by_cases spare : ∃ w, (J.Adj a w ∨ J.Adj b w) ∧ 4 ≤ J.degree w
        · obtain ⟨w,edge,large⟩ := spare
          rcases edge with left | right
          · exact delete_defect_at_large_neighbor J ab far atA left large base rest small
          · exact delete_defect_at_large_neighbor J ab.symm (fun e => far e.symm) atB right large
              base (fun z zb za => rest z za zb) small
        · apply hard X J a b conn ab far atA atB lo hi rest _ independent
          intro w edge
          have other : w ≠ a ∧ w ≠ b := by
            rcases edge with left | right
            · exact ⟨left.ne.symm, fun eq => far (eq ▸ left)⟩
            · exact ⟨fun eq => far (eq ▸ right.symm),right.ne.symm⟩
          have low := rest w other.1 other.2
          have upper : ¬ 4 ≤ J.degree w := fun h => spare ⟨w,edge,h⟩
          omega
      · apply reduce_disconnected J {a,b} lo conn _ base _ small
        · simp [ab]
        · intro z hz
          have ne : z ≠ a ∧ z ≠ b := by simpa using hz
          exact rest z ne.1 ne.2
    have twoCase (J : SimpleGraph X) [DecidableRel J.Adj] (a b : X) (ab : a ≠ b)
        (far : ¬ J.Adj a b) (atA : J.degree a = 2) (atB : J.degree b = 2)
        (rest : ∀ z, z ≠ a → z ≠ b → 3 ≤ J.degree z) : Dyadic J := by
      let quota (x : X) := if x = a ∨ x = b then 2 else 3
      have count_degree (L : SimpleGraph X) [DecidableRel L.Adj] (x : X) :
          Nat.card (L.neighborSet x) = L.degree x := by
        rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
      have bounded (x : X) : quota x ≤ 3 := by dsimp [quota]; split <;> decide
      have feasible (x : X) : quota x ≤ Nat.card (J.neighborSet x) := by
        rw [count_degree]
        by_cases mark : x = a ∨ x = b
        · rw [show quota x = 2 from if_pos mark]
          rcases mark with rfl | rfl
          · exact atA.ge
          · exact atB.ge
        · have ha : x ≠ a := fun eq => mark (Or.inl eq)
          have hb : x ≠ b := fun eq => mark (Or.inr eq)
          simpa only [quota, if_neg mark] using rest x ha hb
      obtain ⟨K, sub, keeps, independent⟩ :=
        W402Short.EdgeMinimal.independent_high_vertices J quota bounded feasible
      have minK (x : X) : quota x ≤ K.degree x := by simpa only [count_degree] using keeps x
      have atAK : K.degree a = 2 := le_antisymm
        ((SimpleGraph.degree_le_of_le (v := a) sub).trans atA.le) (by simpa [quota] using minK a)
      have atBK : K.degree b = 2 := le_antisymm
        ((SimpleGraph.degree_le_of_le (v := b) sub).trans atB.le) (by simpa [quota] using minK b)
      have restK (x : X) (ha : x ≠ a) (hb : x ≠ b) : 3 ≤ K.degree x := by
        simpa only [quota, if_neg (not_or.mpr ⟨ha,hb⟩)] using minK x
      have highK (u v : X) (edge : K.Adj u v) (hu : 4 ≤ K.degree u) (hv : 4 ≤ K.degree v) : False :=
        independent _ _ edge (by simpa only [count_degree] using hu) (by simpa only [count_degree] using hv)
      obtain ⟨e,positive,contained⟩ := minimalCase K a b ab (fun edge => far (sub edge)) atAK atBK restK highK
      exact ⟨e,positive,contained.trans (IsContained.of_le sub)⟩
    obtain ⟨a,b,diff,rest⟩ := mark_two H D (by omega) fewD ordinaryH
    have fill {u v : X} (large : H.degree v ≠ 2)
        (outside : ∀ z, z ≠ u → z ≠ v → 3 ≤ H.degree z) : ∀ z, z ≠ u → 3 ≤ H.degree z := by
      intro z zu
      by_cases zv : z = v
      · subst z
        have := floorH v
        omega
      · exact outside z zu zv
    by_cases atA : H.degree a = 2
    · by_cases atB : H.degree b = 2
      · by_cases edge : H.Adj a b
        · exact adjacent_defects_force_cycle H edge atA atB floorH rest small
        · exact twoCase H a b diff edge atA atB rest
      · exact delete_single_defect H a atA (fill atB rest) small
    · have flipped := fun z (zb : z ≠ b) (za : z ≠ a) => rest z za zb
      have away := fill atA flipped
      by_cases atB : H.degree b = 2
      · exact delete_single_defect H b atB away small
      · apply reduce_no_defects H a _ twoCase small
        intro z
        by_cases zb : z = b
        · subst z
          have := floorH b
          omega
        · exact away z zb
  exact allN _ V G M rfl many cap few floor ordinary

end W402

#print axioms W402.suffice_uniform_minimal
