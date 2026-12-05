import ColumnEmbeddings

namespace VegaColumns

/-- Clockwise distance between representatives in the cyclic order with period N. -/
def arcGap (N p q : Nat) : Nat := if p ≤ q then q-p else N+q-p

private theorem gap_lt {N p q : Nat} (hp : p<N) (hq : q<N) : arcGap N p q<N := by
  unfold arcGap
  split <;> omega

private theorem gap_rotated {N a p q : Nat} (ha : a<N) (hp : p<N) (hq : q<N) :
    arcGap N (arcGap N a p) (arcGap N a q) = arcGap N p q := by
  by_cases ap : a≤p <;> by_cases aq : a≤q <;> by_cases pq : p≤q <;>
    simp [arcGap,ap,aq,pq] <;> first | (split <;> omega) | omega

theorem registered_core_gap {d p q : Nat} (hp : p<3*d-1) (hq : q<3*d-1) :
    coreEdge d p q ↔ d ≤ arcGap (3*d-1) p q ∧ arcGap (3*d-1) p q ≤ 2*d-1 := by
  unfold coreEdge arcGap
  by_cases h : p ≤ q
  · have eq : q+(3*d-1)-p = (q-p)+(3*d-1) := by omega
    rw [if_pos h, eq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : q-p < 3*d-1)]
  · rw [if_neg h, Nat.mod_eq_of_lt (by omega : q+(3*d-1)-p < 3*d-1)]
    omega

private def backwards (d r : Nat) := if r < d then 0 else 3*d-1-r

private theorem distance_bound_from_max {d r s : Nat} (hd : 2≤d)
    (hs : s<3*d-1)
    (rz : r<d ∨ 2*d≤r) (sy : s<d ∨ 2*d≤s)
    (positive : 0 < backwards d r) (maximal : backwards d s ≤ backwards d r) :
    arcGap (3*d-1) r s ≤ 2*d-1 := by
  unfold backwards at positive maximal
  by_cases rlo : r < d
  · simp [rlo] at positive
  · rw [if_neg rlo] at positive maximal
    by_cases slo : s < d
    · unfold arcGap
      split <;> omega
    · rw [if_neg slo] at maximal
      unfold arcGap
      split <;> omega

private theorem chooseMax {α : Type} (score : α → Nat) (initial : α) (members : List α) :
    ∃ z, (z=initial ∨ z∈members) ∧ score initial ≤ score z ∧
      ∀ y∈members, score y ≤ score z := by
  induction members generalizing initial with
  | nil => exact ⟨initial, Or.inl rfl, Nat.le_refl _, by simp⟩
  | cons x xs ih =>
    by_cases larger : score initial ≤ score x
    · obtain ⟨z,hz,hx,rest⟩ := ih x
      refine ⟨z, ?_, Nat.le_trans larger hx, ?_⟩
      · right
        exact List.mem_cons.mpr hz
      · intro y hy
        rcases List.mem_cons.mp hy with eq | inTail
        · simpa [eq] using hx
        · exact rest y inTail
    · obtain ⟨z,hz,hi,rest⟩ := ih initial
      refine ⟨z, ?_, hi, ?_⟩
      · rcases hz with eq | hin
        · exact Or.inl eq
        · exact Or.inr (List.mem_cons_of_mem _ hin)
      · intro y hy
        rcases List.mem_cons.mp hy with eq | inTail
        · subst y
          omega
        · exact rest y inTail

/-- Every nonempty independent core family lies in an arc of d consecutive residues;
the starting residue can itself be selected in the family. -/
theorem independent_core_cyclic_interval {d : Nat} (hd : 2 ≤ d)
    (members : List (Fin (3*d-1))) (anchor : Fin (3*d-1)) (present : anchor ∈ members)
    (independent : ∀ p∈members, ∀ q∈members, ¬ coreEdge d p.val q.val) :
    ∃ start ∈ members, ∀ p ∈ members, arcGap (3*d-1) start.val p.val < d := by
  let residue (p : Fin (3*d-1)) := arcGap (3*d-1) anchor.val p.val
  have bounded (p : Fin (3*d-1)) : residue p < 3*d-1 := gap_lt anchor.isLt p.isLt
  have allowed (p : Fin (3*d-1)) (hp : p∈members) : residue p<d ∨ 2*d≤residue p := by
    have forbidden := independent anchor present p hp
    rw [registered_core_gap anchor.isLt p.isLt] at forbidden
    change ¬(d ≤ residue p ∧ residue p ≤ 2*d-1) at forbidden
    omega
  obtain ⟨z,whereZ,_,largest⟩ := chooseMax (fun p => backwards d (residue p)) anchor members
  have hz : z∈members := by
    rcases whereZ with eq | hin
    · simpa [eq] using present
    · exact hin
  by_cases noBack : backwards d (residue z)=0
  · refine ⟨anchor,present,?_⟩
    intro p hp
    change residue p<d
    have maxP := largest p hp
    change backwards d (residue p) ≤ backwards d (residue z) at maxP
    rw [noBack] at maxP
    have bound := bounded p
    by_cases lo : residue p<d
    · exact lo
    · simp [backwards, lo] at maxP
      omega
  · refine ⟨z,hz,?_⟩
    intro p hp
    have maxP := largest p hp
    have pos : 0 < backwards d (residue z) := by omega
    have near := distance_bound_from_max hd (bounded p) (allowed z hz)
      (allowed p hp) pos maxP
    change arcGap (3*d-1) (arcGap (3*d-1) anchor.val z.val) (arcGap (3*d-1) anchor.val p.val) ≤ 2*d-1 at near
    rw [gap_rotated anchor.isLt z.isLt p.isLt] at near
    have forbidden := independent z hz p hp
    rw [registered_core_gap z.isLt p.isLt] at forbidden
    omega

end VegaColumns
#print axioms VegaColumns.registered_core_gap
#print axioms VegaColumns.independent_core_cyclic_interval
