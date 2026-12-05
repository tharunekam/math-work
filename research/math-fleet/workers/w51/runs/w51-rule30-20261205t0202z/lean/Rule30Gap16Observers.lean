import FormalConjectures.Other.Rule30
import Rule30Gap16Maximum
import Rule30Gap16Count
import Rule30Gap16SharpTime

/-! Sharp observer counts and onset thresholds for the sixteen-column western return. -/

namespace W51.Rule30Western16
open W51.Gap16Packed.Arrival W51.Gap16Packed.Spacetime W51.Gap16Packed.SpacetimeArrival

/-- Equality of finite physical records at the singleton's fixed western
columns, aligning each observer by its own first black cell. -/
def PhysicalPrefix (a b R : Nat) : Prop :=
  ∀ j≤R, Rule30.state (a+j) (-(a:Int))=Rule30.state (b+j) (-(b:Int))

private theorem prefix_iff (a b R : Nat) : Prefix a b R ↔ PhysicalPrefix a b R := by
  simp only [Prefix,PhysicalPrefix,physical_trace Rule30.state (fun _ => rfl) (fun _ _ => rfl)]

theorem sharp_record_onset (d : Nat) : PhysicalPrefix d (d+16) 87866 ↔ 29466≤d :=
  (prefix_iff _ _ _).symm.trans (W51.Gap16Packed.ArrivalCertificate.sharp_onset d)

theorem exact_record_count (d : Nat) :
    ∃! i : Fin 29482, PhysicalPrefix i.val d 87866 := by
  obtain ⟨i,hi,only⟩ := W51.Gap16Packed.ObservedRecords.exact_count d
  exact ⟨i,(prefix_iff _ _ _).mp hi,fun j hj => only j ((prefix_iff _ _ _).mpr hj)⟩

theorem sharp_cycle_time (t : Nat) :
    ((∀ (j : Nat), j≤87866 → Rule30.state t ((j:Int)-(t:Int)) =
        Rule30.state (t+16) ((j:Int)-((t+16:Nat):Int))) ↔ 117324≤t) ∧
    ((∀ (j : Nat), j≤87867 → Rule30.state t ((j:Int)-(t:Int)) =
        Rule30.state (t+32) ((j:Int)-((t+32:Nat):Int))) ↔ 117324≤t) := by
  simpa only [Window,physical Rule30.state (fun _ => rfl) (fun _ _ => rfl)] using
    W51.Gap16Packed.SharpTime.exact_time t

end W51.Rule30Western16
