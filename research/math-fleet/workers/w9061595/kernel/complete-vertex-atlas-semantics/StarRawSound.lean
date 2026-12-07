import StarRawMasks

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace E19Star.Raw
open E19Enum EFL11.Cyclic EFL11.PaletteCheck EFL11.MaskCore EFL11.MaskPalette

private theorem summarize_sound (labels B colors : List Nat)
    (h : (summarize labels B colors).good = true) :
    let b := summarize labels B colors
    let rs := rawRows B colors
    (rs.all fun p => decide (p.1 < 165)) = true ∧ (scan useMask rs).2 = true ∧
      b.used = unionWith useMask rs ∧ b.links = unionWith (edgeMask labels) rs := by
  induction B generalizing colors with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons i is ih =>
    let c := pointOf (colors.headD 0)
    let tailRows := rawRows is colors.tail
    let tailBase := summarize labels is colors.tail
    change ((decide (i<165) && tailBase.good) && (use i c.val &&& tailBase.used == 0)) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨hi,ht⟩,dis⟩ := h
    obtain ⟨valid,sep,used,linked⟩ := ih colors.tail ht
    change tailBase.used = unionWith useMask tailRows at used
    change tailBase.links = unionWith (edgeMask labels) tailRows at linked
    have useEq := use_correct hi c
    have edgeEq := edges_correct labels hi c
    change ((decide (i<165) && tailRows.all (fun p => decide (p.1<165))) = true) ∧
      ((scan useMask tailRows).2 && decide (useMask (i,c) &&& (scan useMask tailRows).1 = 0)) = true ∧
      (use i c.val ||| tailBase.used) = (useMask (i,c) ||| unionWith useMask tailRows) ∧
      (edges labels i ||| tailBase.links) = (edgeMask labels (i,c) ||| unionWith (edgeMask labels) tailRows)
    rw [useEq,used] at dis
    refine ⟨?_,?_,?_,?_⟩
    · exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hi,valid⟩
    · rw [scan_union]
      exact Bool.and_eq_true_iff.mpr ⟨sep,decide_eq_true dis⟩
    · rw [useEq,used]
    · rw [edgeEq,linked]

theorem chartCore_sound (B labels colors : List Nat) (left right spare : Nat)
    (h : chartCore B labels colors left right spare = true) :
    chartOK B labels colors left right spare = true := by
  simp only [chartCore,chartBody,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨ord,⟨ok,sub⟩,arms⟩ := h
  obtain ⟨bounds,sep,used,linked⟩ := summarize_sound labels B colors ok
  have allowed : self labels ||| (summarize labels B colors).links =
      allowedMask labels (rawRows B colors) := by rw [self_correct,linked]; rfl
  rw [used,allowed] at sub
  rw [used,allowed] at arms
  simp only [chartOK,fastOK,Bool.and_eq_true,decide_eq_true_eq,scan_union]
  refine ⟨⟨⟨⟨label_sound labels ord,bounds⟩,sep⟩,sub⟩,?_⟩
  apply List.all_eq_true.mpr
  intro i hi
  have h := List.all_eq_true.mp arms i hi
  cases flag : ((left ||| right) ||| spare).testBit i with
  | false => rfl
  | true =>
    simp only [flag,if_true] at h ⊢
    exact arm_sound labels left right i _ _ (List.mem_range.mp hi) h

#print axioms chartCore_sound
end E19Star.Raw
