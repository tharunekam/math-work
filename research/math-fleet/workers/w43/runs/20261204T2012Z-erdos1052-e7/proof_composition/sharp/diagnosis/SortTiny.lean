import SharpPackingData
/-! Isolate the standard list sort on a concrete two-element input. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
example : ([131071, 63463] : List Nat).mergeSort (fun a b => a ≤ b) = [63463, 131071] := by decide +kernel
