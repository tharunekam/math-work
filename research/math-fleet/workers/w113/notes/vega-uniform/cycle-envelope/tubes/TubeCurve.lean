import TubeScheduleMeaning
import TubeTargetMeaning
import TubeInterpolation

namespace VegaCycleTubes
noncomputable section

def cycleCapacity (mask : Nat) (i : Fin 13) : ℝ := if bit mask i.val then 1/5 else 0
def uniformCapacity (_ : Fin 13) : ℝ := 1/13
def curve (mask : Nat) (t : ℝ) := VegaTube.mix t (cycleCapacity mask) uniformCapacity
def directionalCost (k : Fin 66) (t : ℝ) :=
  polarizedTarget (selectedTarget slotValue t (schedule k).2) t t

theorem cap_coordinate (mask j : Nat) (hi : j≤4) (i : Fin 13) :
    (cap mask j i.val : ℝ)/(130*(denominator j : ℝ)) = curve mask (slotValue j) i := by
  rw [cap_normalized _ _ _ hi]
  unfold curve VegaTube.mix cycleCapacity uniformCapacity
  ring

theorem polarized_subsegment (k : Nat) (a b t : ℝ) (hab : a<b) :
    VegaTube.bernstein ((t-a)/(b-a)) (polarizedTarget k a a) (polarizedTarget k a b)
      (polarizedTarget k b b) = polarizedTarget k t t := by
  unfold VegaTube.bernstein polarizedTarget
  field_simp [(sub_pos.mpr hab).ne']
  <;> ring

theorem curve_subsegment (mask : Nat) (a b t : ℝ) (hab : a<b) :
    VegaTube.mix ((t-a)/(b-a)) (curve mask a) (curve mask b) = curve mask t :=
  VegaTube.mix_subsegment a b t hab (cycleCapacity mask) uniformCapacity

theorem select_original_span (k : Fin 66) (t : ℝ) (h0 : 0≤t) (h1 : t≤1) :
    ∃ x∈(schedule k).2, valid (schedule k).1 x=true ∧
      slotValue x.lo≤t ∧ t≤slotValue x.hi ∧
      polarizedTarget x.target t t=directionalCost k t := by
  obtain ⟨x,hx,hv,hl,hr,ht⟩ := every_parameter_has_span slotValue
    (fun _ _ h => le_of_lt (lt_of_not_ge h)) k t
    (by simpa [slotValue,numerator,denominator] using h0)
    (by simpa [slotValue,numerator,denominator] using h1)
  exact ⟨x,hx,hv,hl,hr,by simp only [directionalCost,ht]⟩

end
end VegaCycleTubes
#print axioms VegaCycleTubes.cap_coordinate
#print axioms VegaCycleTubes.polarized_subsegment
#print axioms VegaCycleTubes.select_original_span
