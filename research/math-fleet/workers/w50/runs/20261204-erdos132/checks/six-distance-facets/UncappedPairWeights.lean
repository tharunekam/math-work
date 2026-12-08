import UncappedPairBound
namespace Erdos132.UncappedPairBound
open Erdos132.SixPinClique (Bank)

/-- A per-colour uniform six-spoke bound clears every pair at once. -/
def bounded (b : Bank) (m : Nat→Nat) : Bool :=
  (List.range 5).all fun c=>decide (b.base.count c+2*m c+1≤13) &&
    b.stars.all (fun s=>decide ((spokes s).count c≤m c))

theorem checked_of_bounded (b : Bank) (i : Nat) (m : Nat→Nat) (green : bounded b m=true) :
    checked b i=true := by
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨sum,localBounds⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp green c hc)
  have upper:=of_decide_eq_true sum
  have each {v : Nat × Nat} (hit : v∈tags b c) : v.2≤m c := by
    obtain ⟨s,hs,rfl⟩:=List.mem_map.mp hit
    exact of_decide_eq_true (List.all_eq_true.mp localBounds s hs)
  apply List.all_eq_true.mpr
  intro v hv
  apply List.all_eq_true.mpr
  intro w hw
  have a:=each hv
  have d:=each hw
  have room : b.base.count c+v.2+w.2+1≤13 := by omega
  unfold cases
  split
  · exact if_pos room
  · rfl
end Erdos132.UncappedPairBound
#print axioms Erdos132.UncappedPairBound.checked_of_bounded
