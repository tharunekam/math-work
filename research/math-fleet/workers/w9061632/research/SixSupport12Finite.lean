module
public import AbstractPencilChart

@[expose] public section
namespace E19Twelve
def sixEntries : List (Nat × Fin 12) := [(31,0), (66,8), (68,5), (72,2), (80,11), (130,4), (132,7), (136,5), (144,9), (225,1), (257,6), (260,1), (264,3), (272,4), (290,2), (320,9), (384,10), (513,8), (514,10), (520,9), (528,6), (548,3), (576,7), (640,2), (768,0), (1025,3), (1026,9), (1028,2), (1040,10), (1064,4), (1088,6), (1152,8), (1280,7), (1536,5), (2049,2), (2050,11), (2052,4), (2056,7), (2096,5), (2112,3), (2176,6), (2304,8), (2560,1), (3072,0), (4097,11), (4098,7), (4100,6), (4104,8), (4112,2), (4128,0), (4160,10), (4224,3), (4352,5), (4608,4), (5120,1), (6144,9)]

def sixEntry : Fin 56 → Nat × Fin 12 := fun i => sixEntries[i.val]'(by simpa [sixEntries] using i.isLt)

set_option maxRecDepth 40000
set_option maxHeartbeats 0

theorem six_large_indices : ∀ r : Fin 6, ∃ i : Fin 56,
    (sixEntry i).1 = standardPencilMask r := by decide +kernel

theorem six_double_indices : ∀ i j : Fin 13, i < j →
    (∀ r : Fin 6, ¬ ((standardPencilMask r).testBit i.val = true ∧
                       (standardPencilMask r).testBit j.val = true)) →
    ∃ k : Fin 56, ∀ u : Fin 13, (sixEntry k).1.testBit u.val = decide (u = i ∨ u = j) := by
  decide +kernel

theorem six_safe_indices : ∀ i j : Fin 56, (sixEntry i).2 = (sixEntry j).2 →
    (sixEntry i).1 ≠ (sixEntry j).1 → ∀ u : Fin 13,
      ¬ ((sixEntry i).1.testBit u.val = true ∧ (sixEntry j).1.testBit u.val = true) := by
  decide +kernel

/-- If a family is represented extensionally by the six canonical large masks
and residual two-point masks, its conflict relation admits twelve colors. -/
theorem six_mask_coloring {V : Type} (inc : V → Fin 13 → Bool)
    (extensional : ∀ a b, (∀ u, inc a u = inc b u) → a = b)
    (represent : ∀ a, ∃ i : Fin 56, ∀ u, inc a u = (sixEntry i).1.testBit u.val) :
    ∃ color : V → Fin 12, ∀ a b, a ≠ b →
        (∃ u, inc a u = true ∧ inc b u = true) → color a ≠ color b := by
  classical
  let i (a : V) := Classical.choose (represent a)
  have h (a : V) := Classical.choose_spec (represent a)
  refine ⟨fun a => (sixEntry (i a)).2, ?_⟩
  intro a b distinct hit equal
  obtain ⟨u,hu,hv⟩ := hit
  have diff : (sixEntry (i a)).1 ≠ (sixEntry (i b)).1 := by
    intro same
    apply distinct
    apply extensional
    intro v
    calc
      inc a v = (sixEntry (i a)).1.testBit v.val := h a v
      _ = (sixEntry (i b)).1.testBit v.val := congrArg (fun m : Nat => m.testBit v.val) same
      _ = inc b v := (h b v).symm
  exact six_safe_indices (i a) (i b) equal diff u ⟨(h a u).symm.trans hu,(h b u).symm.trans hv⟩

#print axioms six_large_indices
#print axioms six_double_indices
#print axioms six_safe_indices
#print axioms six_mask_coloring
end E19Twelve
