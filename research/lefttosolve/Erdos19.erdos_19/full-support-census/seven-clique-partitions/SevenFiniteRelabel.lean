import SevenRelabel

namespace E19Seven

/-- Restrict an isomorphism of incidence columns to the actual thirteen points.
The input incidence may be defined arbitrarily beyond these thirteen labels. -/
theorem thirteen_incidence_isomorphism (orig : Nat → Nat → Bool)
    (on : Nat → Bool) (model : List Nat) (size : model.length = 7)
    (bound : ∀ m ∈ model, m < 2^13)
    (key : ((List.range 13).map (addSeventh (signature orig) on)).Perm (columnsOf model)) :
    ∃ f g : Fin 13 → Fin 13, (∀ p, g (f p) = p) ∧ (∀ p, f (g p) = p) ∧
      ∀ i : Fin 7, ∀ p : Fin 13,
        (if i.val < 6 then orig i.val p.val else on p.val) = true ↔
          model[i.val]!.testBit (f p).val = true := by
  let cut := fun (f : Nat → Bool) (p : Nat) => decide (p < 13) && f p
  let old := fun i => cut (orig i)
  let extra := cut on
  have agree : (List.range 13).map (addSeventh (signature old) extra) =
      (List.range 13).map (addSeventh (signature orig) on) := by
    apply List.map_congr_left
    intro p hp
    simp [addSeventh,signature,old,extra,cut,List.mem_range.mp hp]
  have outside (i : Fin 7) (p : Nat)
      (hit : (if i.val<6 then old i.val p else extra p) = true) : p ∈ List.range 13 := by
    apply List.mem_range.mpr
    apply Classical.byContradiction
    intro h
    split at hit <;> simp [old,extra,cut,h] at hit
  have bounded (i : Fin 7) (p : Nat) (hit : model[i.val]!.testBit p = true) :
      p ∈ List.range 13 := by
    apply List.mem_range.mpr
    apply Classical.byContradiction
    intro h
    have idx : i.val < model.length := by simpa only [size] using i.isLt
    have member : model[i.val]! ∈ model := by
      rw [getElem!_pos model i.val idx]
      exact List.getElem_mem idx
    have upper : model[i.val]! < 2^p :=
      Nat.lt_of_lt_of_le (bound _ member) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h))
    rw [Nat.testBit_lt_two_pow upper] at hit
    contradiction
  obtain ⟨F,G,left,right,transport,fixed⟩ :=
    incidence_isomorphism (List.range 13) old extra model size List.nodup_range
      outside bounded (by rw [agree]; exact key)
  have Fsmall (p : Fin 13) : F p.val < 13 := by
    apply Classical.byContradiction
    intro h
    have absent : F p.val ∉ List.range 13 := fun h' => h (List.mem_range.mp h')
    have same := congrArg G (fixed (F p.val) absent absent)
    have eq : F p.val = p.val := by simpa only [left] using same
    exact h (eq.symm ▸ p.isLt)
  have Gsmall (p : Fin 13) : G p.val < 13 := by
    apply Classical.byContradiction
    intro h
    have absent : G p.val ∉ List.range 13 := fun h' => h (List.mem_range.mp h')
    have eq : p.val = G p.val := (right p.val).symm.trans (fixed (G p.val) absent absent)
    exact h (eq ▸ p.isLt)
  let f := fun p : Fin 13 => (⟨F p.val,Fsmall p⟩ : Fin 13)
  let g := fun p : Fin 13 => (⟨G p.val,Gsmall p⟩ : Fin 13)
  refine ⟨f,g,fun p => Fin.ext (left p.val),fun p => Fin.ext (right p.val),?_⟩
  intro i p
  simpa [old,extra,cut,p.isLt,f] using transport i p.val

end E19Seven
#print axioms E19Seven.thirteen_incidence_isomorphism
