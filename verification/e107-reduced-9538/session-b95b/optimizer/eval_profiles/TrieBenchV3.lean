import optimized_array_v3
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def work (n : Nat) : Nat :=
  let pair := (List.range n).foldl (fun (state : E107Optimized.PArray Nat × Nat) i =>
    let idx := (1277 * i + 6151) % 9538
    let a := state.1.setIfInBounds idx (i + 1)
    (a, state.2 + a.getD idx)) (E107Optimized.PArray.replicate 9538 0, 0)
  pair.2
private theorem checked : work 128 = 8256 := by decide +kernel
#print axioms checked
