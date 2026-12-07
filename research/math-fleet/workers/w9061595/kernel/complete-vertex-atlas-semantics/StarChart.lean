import StarDistinct
import StarLinks

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace E19Star
open E19Enum EFL11.Cyclic EFL11.PaletteCheck EFL11.MaskCore EFL11.MaskPalette

/-- Pointwise availability of a row can be witnessed by any subset of the final rows. -/
private theorem available_from_rows (S : Finset Block) (labels : List Nat)
    (injective : Function.Injective (lab labels)) (rows : List R) (p : R)
    (inside : ∀ r ∈ rows, decodeBlock r.1 ∈ S) (valid : ∀ r ∈ rows, r.1 < 165)
    (bits : ∀ v ∈ decodeBlock p.1, (allowedMask labels rows).testBit (key v p.2) = true) :
    available S (lab labels) (decodeBlock p.1) p.2 := by
  intro v hv w eqn
  rcases allowedBit labels rows v p.2 (bits v hv) with self | ⟨r,hr,u,hu,hv',color⟩
  · exact Or.inl (injective (add_left_cancel (eqn.trans self))).symm
  · have same : w = u := injective (add_left_cancel (eqn.trans color))
    exact Or.inr ⟨decodeBlock r.1,inside r hr,(legalCard r.1 (valid r hr)).ge,
      hv',same.symm ▸ hu⟩

/-- A list representation can be used even if two rows happen to have the same decoded block. -/
private theorem palette_from_rows (s : State) (labels : List Nat) (rows : List R)
    (mapEq : rows.map (fun p => decodeBlock p.1) = s.map decodeBlock)
    (injective : Function.Injective (lab labels))
    (suitable : ∀ r ∈ rows, available (decodeState s) (lab labels) (decodeBlock r.1) r.2)
    (proper : ∀ r ∈ rows, ∀ u ∈ rows, decodeBlock r.1 ≠ decodeBlock u.1 →
      (decodeBlock r.1 ∩ decodeBlock u.1).Nonempty → r.2 ≠ u.2) : hasPalette (decodeState s) := by
  classical
  have existsRow (E : Block) (he : E ∈ decodeState s) : ∃ r ∈ rows, decodeBlock r.1 = E := by
    have h := List.mem_toFinset.mp he
    change E ∈ s.map decodeBlock at h
    rw [← mapEq] at h
    exact List.mem_map.mp h
  let pick (E : Block) : R := if h : E ∈ decodeState s then (existsRow E h).choose else (0,0)
  have chosen (E : Block) (he : E ∈ decodeState s) : pick E ∈ rows ∧ decodeBlock (pick E).1 = E := by
    simpa only [pick,dif_pos he] using (existsRow E he).choose_spec
  refine ⟨lab labels,injective,fun E => (pick E).2,?_,?_⟩
  · intro E he
    obtain ⟨h,eq⟩ := chosen E he
    simpa only [eq] using suitable (pick E) h
  · intro E he F hf ne meet
    obtain ⟨er,eqE⟩ := chosen E he
    obtain ⟨fr,eqF⟩ := chosen F hf
    exact proper (pick E) er (pick F) fr (by simpa only [eqE,eqF] using ne)
      (by simpa only [eqE,eqF] using meet)

/-- Every covered matching extends the base palette. -/
theorem chart_sound (B labels colors : List Nat) (left right spare q : Nat)
    (chart : chartOK B labels colors left right spare = true)
    (matching : IsMatching q) (cover : covers (left ||| right) spare q = true) :
    hasPalette (decodeState (extend 10 B q)) := by
  let old := rawRows B colors
  let arm := chartRow labels left right
  let newRows := (pairsOf q).map arm
  let S := decodeState (extend 10 B q)
  have ids : (old ++ newRows).map (fun p : R => decodeBlock p.1) =
       (extend 10 B q).map decodeBlock := by
    simp only [old,newRows,arm,extend,List.map_append,List.map_map,raw_blocks] <;> rfl
  have belongs {p : R} (h : p ∈ old ++ newRows) : decodeBlock p.1 ∈ S := by
    apply List.mem_toFinset.mpr
    change decodeBlock p.1 ∈ (extend 10 B q).map decodeBlock
    rw [← ids]
    exact List.mem_map.mpr ⟨p,h,rfl⟩
  have base : fastOK B labels colors = true := by
    simp only [chartOK,Bool.and_eq_true] at chart
    exact chart.1
  change (((orderOK labels && (old.all fun p => decide (p.1 < 165))) &&
    (scan useMask old).2) && decide ((scan useMask old).1 &&& allowedMask labels old =
      (scan useMask old).1)) = true at base
  simp only [orderOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,and_assoc] at base
  obtain ⟨inverse,valid,sep,sub⟩ := base
  have injective : Function.Injective (lab labels) := fun x y eq =>
    (inverse x).symm.trans ((congrArg (unlab labels) eq).trans (inverse y))
  rw [scan_union] at sub
  have inside (p : R) (hp : p ∈ old) : decodeBlock p.1 ∈ S := belongs (List.mem_append_left _ hp)
  have oldBit {p : R} (hp : p ∈ old) {v : Point} (vm : v ∈ decodeBlock p.1) :
      (unionWith useMask old).testBit (key v p.2) = true :=
    (unionWith_bit _ _ _).mpr ⟨p,hp,useBit p vm⟩
  have fresh (i : Nat) (hi : i ∈ pairsOf q) :
      useMask (arm i) &&& unionWith useMask old = 0 ∧
      useMask (arm i) &&& (allowedMask labels old ||| edgeMask labels (arm i)) = useMask (arm i) :=
    of_decide_eq_true (rowOK_of_chart chart cover hi)
  have freshMember (i : Nat) (hi : i ∈ pairsOf q) : arm i ∈ newRows :=
    List.mem_map.mpr ⟨i,hi,rfl⟩
  have cross {p : R} (hp : p ∈ old) {i : Nat} (hi : i ∈ pairsOf q)
      {v : Point} (vp : v ∈ decodeBlock p.1) (vi : v ∈ decodeBlock (arm i).1) :
      (arm i).2 ≠ p.2 := by
    intro eq
    exact separate_bit (fresh i hi).1 (useBit (arm i) vi) (by simpa only [eq] using oldBit hp vp)
  apply palette_from_rows (extend 10 B q) labels (old ++ newRows) ids injective
  · intro p hp
    rcases List.mem_append.mp hp with op | mk
    · exact available_from_rows S labels injective old p inside valid
        (fun _ vm => subset_bit sub (oldBit op vm))
    · obtain ⟨i,mi,rfl⟩ := List.mem_map.mp mk
      apply available_from_rows S labels injective (arm i :: old) (arm i)
      · intro r hr
        rcases List.mem_cons.mp hr with eq | h
        · exact eq.symm ▸ belongs (List.mem_append_right _ (freshMember i mi))
        · exact inside r h
      · intro r hr
        rcases List.mem_cons.mp hr with eq | h
        · rw [eq]
          exact (edge_bounds (List.mem_range.mp (List.mem_filter.mp mi).1)).2.2
        · exact valid r h
      · intro v hv
        have bit := subset_bit (fresh i mi).2 (useBit (arm i) hv)
        simpa only [allowedMask,unionWith,Nat.or_assoc,Nat.or_left_comm,Nat.or_comm] using bit
  · intro p hp r hr ne meet
    obtain ⟨v,vm⟩ := meet
    obtain ⟨vp,vr⟩ := Finset.mem_inter.mp vm
    rcases List.mem_append.mp hp with pold | pm <;> rcases List.mem_append.mp hr with rold | rm
    · have diff : p ≠ r := fun eq => ne (congrArg (fun t : R => decodeBlock t.1) eq)
      have forbid := scan_disjoint useMask old sep p pold r rold diff _ (useBit p vp)
      intro eq
      exact forbid (by simpa only [eq] using useBit r vr)
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp rm
      exact (cross pold hj vp vr).symm
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp pm
      exact cross rold hi vr vp
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp pm
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp rm
      have diff : i ≠ j := fun eq => ne (congrArg (fun k => decodeBlock (arm k).1) eq)
      exact arm_colors_distinct injective cover hi hj diff (matching.2 i hi j hj diff)

#print axioms chart_sound
end E19Star
