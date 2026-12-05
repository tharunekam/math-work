import ColumnEmbeddings
import ThreeColors

namespace VegaColumns

private theorem twoFree (all bad : List Nat) (hn : all.Nodup) (len : bad.length+2 ≤ all.length) :
    ∃ a b : Nat, a ∈ all ∧ b ∈ all ∧ a ∉ bad ∧ b ∉ bad ∧ a≠b := by
  induction bad generalizing all with
  | nil =>
    cases all with
    | nil => simp at len
    | cons x xs =>
      cases xs with
      | nil => simp at len
      | cons y ys =>
        have hxy : x ≠ y := by
          intro eq
          exact (List.nodup_cons.mp hn).1 (by simp [eq])
        exact ⟨x, y, by simp, by simp, by simp, by simp, hxy⟩
  | cons c cs ih =>
    have cut := List.le_length_erase (a:=c) (l:=all)
    have len' : cs.length+2 ≤ (all.erase c).length := by simp only [List.length_cons] at len; omega
    rcases ih (all.erase c) (hn.erase c) len' with ⟨a,b,ha,hb,ua,ub,ne⟩
    have ea := hn.mem_erase_iff.mp ha
    have eb := hn.mem_erase_iff.mp hb
    exact ⟨a,b,ea.2,eb.2,by simp [ea.1,ua],by simp [eb.1,ub],ne⟩

def usedColumns {d : Nat} (del : List (Fin (3*d-1))) : List Nat :=
  del.map (fun p => (coordinates p).col.val)

theorem two_untouched {d : Nat} (hd : 2 ≤ d) (del : List (Fin (3*d-1)))
    (bound : del.length ≤ d-2) :
    ∃ a b : Fin d, a.val < b.val ∧ a.val ∉ usedColumns del ∧ b.val ∉ usedColumns del := by
  have len : (usedColumns del).length+2 ≤ (List.range d).length := by
    simp only [usedColumns,List.length_map,List.length_range]; omega
  obtain ⟨a,b,ha,hb,ua,ub,ne⟩ := twoFree (List.range d) _ List.nodup_range len
  have ha' := List.mem_range.mp ha
  have hb' := List.mem_range.mp hb
  by_cases ab : a < b
  · exact ⟨⟨a,ha'⟩,⟨b,hb'⟩,ab,ua,ub⟩
  · exact ⟨⟨b,hb'⟩,⟨a,ha'⟩,by change b<a; omega,ub,ua⟩

private theorem columnAt {d : Nat} (hd : 2 ≤ d) (p : Position d) :
    (coordinates (inner hd p)).col.val = p.col.val := by
  rcases p with ⟨r,c,hc⟩
  have bound := c.isLt
  cases r with
  | first => simp [inner,number,coordinates,bound]
  | second =>
    have lo : ¬d+c.val < d := by omega
    have hi : d+c.val < 2*d := by omega
    simp [inner,number,coordinates,lo,hi]
  | third =>
    have lo : ¬2*d+c.val < d := by omega
    have hi : ¬2*d+c.val < 2*d := by omega
    simp [inner,number,coordinates,lo,hi]

def remains {d : Nat} (del : List (Fin (3*d-1))) : Vertex d → Prop
  | .inl p => p ∉ del
  | .inr _ => True

def threeColorableAfter {d : Nat} (del : List (Fin (3*d-1))) : Prop :=
  ∃ color : {v : Vertex d // remains del v} → Fin 3,
    ∀ x y, registeredAdj d x.val y.val → color x ≠ color y

private theorem baseEdge (x y : Vertex 2) :
    registeredAdj 2 x y ↔ Vega13Colors.registeredAdj x y := by
  cases x <;> cases y <;> rfl

theorem no_three_after_few_core_deletions {d : Nat} (hd : 2 ≤ d) (del : List (Fin (3*d-1)))
    (bound : del.length ≤ d-2) : ¬threeColorableAfter del := by
  obtain ⟨a,b,lt,ua,ub⟩ := two_untouched hd del bound
  let f : Fin 2 → Fin d := fun i => if i.val=0 then a else b
  have inc : Increasing f := by
    intro i j hij
    have hi : i.val=0 := by omega
    have hj : j.val≠0 := by omega
    simpa only [f,if_pos hi,if_neg hj] using lt
  have free (i : Fin 2) : (f i).val ∉ usedColumns del := by
    by_cases h : i.val = 0
    · simpa only [f,if_pos h] using ua
    · simpa only [f,if_neg h] using ub
  have valid (v : Vertex 2) : remains del (embed (by decide) hd f inc v) := by
    cases v with
    | inr t => trivial
    | inl p =>
      change inner hd (liftPosition (by decide) f inc (coordinates p)) ∉ del
      intro mem
      have bad := List.mem_map_of_mem (f:=fun q : Fin (3*d-1) => (coordinates q).col.val) mem
      rw [columnAt] at bad
      exact free (coordinates p).col bad
  rintro ⟨color, proper⟩
  let incl (x : Fin 13) : {v : Vertex d // remains del v} :=
    ⟨embed (by decide) hd f inc (Vega13Colors.fromIndex x),valid _⟩
  apply Vega13Colors.noThreeColoring (fun x => color (incl x))
  intro x y h
  apply proper
  apply (registered_induced (by decide) hd f inc _ _).mpr
  exact (baseEdge _ _).mpr ((Vega13Colors.flatAdj x y).mp h)

def thirdIndex {d : Nat} (j : Fin (d-1)) : Fin (3*d-1) := ⟨2*d+j.val,by omega⟩

def thirdDeletions (d : Nat) : List (Fin (3*d-1)) := (List.finRange (d-1)).map thirdIndex

private theorem third_remains {d : Nat} (v : Vertex d) : remains (thirdDeletions d) v → kept d v := by
  cases v with
  | inr _ => intro _; trivial
  | inl p =>
    change p ∉ (List.finRange (d-1)).map thirdIndex → p.val < 2*d
    intro keep
    apply Classical.byContradiction
    intro big
    let j : Fin (d-1) := ⟨p.val-2*d,by have := p.isLt; omega⟩
    apply keep
    apply List.mem_map.mpr
    refine ⟨j, List.mem_finRange j, ?_⟩
    apply Fin.ext
    change 2*d+(p.val-2*d)=p.val
    omega

theorem minimum_core_deletions_for_three_colors {d : Nat} (hd : 2 ≤ d) :
    (∃ del : List (Fin (3*d-1)), del.length=d-1 ∧ threeColorableAfter del) ∧
    (∀ del : List (Fin (3*d-1)), threeColorableAfter del → d-1 ≤ del.length) := by
  constructor
  · refine ⟨thirdDeletions d, by simp [thirdDeletions], ?_⟩
    refine ⟨fun x => color d x.val, ?_⟩
    intro x y h
    exact proper_after_third_row_deletion d hd _ _ (third_remains _ x.property) (third_remains _ y.property) h
  · intro del proper
    apply Classical.byContradiction
    intro small
    exact no_three_after_few_core_deletions hd del (by omega) proper

end VegaColumns
#print axioms VegaColumns.two_untouched
#print axioms VegaColumns.no_three_after_few_core_deletions
#print axioms VegaColumns.minimum_core_deletions_for_three_colors
