import Pure280

/-! The published 278-site partition, extended by one blue site at each end, isolates exactly the outermost stride-17 progression and its reflection. -/
namespace Green17Mirror280.Example
open Green17Mirror280
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def value (i : Nat) : Bool := (30595280684794588671048279283063947554154029026242720628342330572401696955913474080 : Nat).testBit i
def interior (i : Nat) : Bool := (15297640342397294335524139641531973777077014513121360314171165286200848477956737040 : Nat).testBit i

def badRows (f : Nat → Bool) : List Nat :=
  (List.range original.clauses.size).filter (fun i => !((original.clauses[i]?.getD []).any (fun p => f p.1 == p.2)))

theorem bad_rows : badRows value = [21764,21771] := by decide +kernel
theorem first_bad : original.clauses[21764]?=some ((List.range 17).map (fun t => (17*t,true))) := by decide +kernel
theorem last_bad : original.clauses[21771]?=some ((List.range 17).map (fun t => (7+17*t,true))) := by decide +kernel
theorem reflected_example (i : Fin 280) : value (279-i.val)=value i.val := by revert i; decide +kernel

theorem red_endpoint_differences (d : Fin 140) :
    (0<d.val ∧ ∀t : Fin 2, interior (278-(2-t.val)*d.val)=true) ↔ d.val∈[55,69,76,137] := by
  revert d; decide +kernel

theorem blue_endpoint_difference (d : Fin 18) :
    (0<d.val ∧ ∀t : Fin 16, interior (278-(16-t.val)*d.val)=false) ↔ d.val=17 := by
  revert d; decide +kernel

#print axioms bad_rows
#print axioms first_bad
#print axioms last_bad
#print axioms red_endpoint_differences
#print axioms blue_endpoint_difference
end Green17Mirror280.Example
