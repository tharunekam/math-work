import Init

private def mulByDigits (cap lanes poly stride : Nat) : Nat :=
  (List.range 9).foldl (fun sum i =>
    let j := i + 1
    if j * stride ≤ cap then sum + j * ((poly <<< (40 * j * stride)) &&& lanes) else sum) 0 &&& lanes

private def digitPolynomial (cap lanes stride : Nat) : Nat :=
  let state := (List.range 5).foldl (fun (st : Nat × Nat × Nat) _ =>
    if st.1 ≤ cap then
      let next := mulByDigits cap lanes st.2.1 st.1
      (st.1 * 10, next, st.2.2 + next)
    else st) (stride, 1, 0)
  state.2.2 &&& lanes

private def periodic (_fuel stride length : Nat) : Nat :=
  ((1 <<< (40*stride*length)) - 1) / ((1 <<< (40*stride)) - 1)

private def positiveDigitProduct : Nat → Nat → Nat
  | 0, _ => 1
  | k+1, n => if n = 0 then 1 else n%10 * positiveDigitProduct k (n/10)

private def packedScores (cap root : Nat) : Nat :=
  let lanes := (1 <<< (40*(cap+1))) - 1
  (List.range root).foldl (fun sum i =>
    let d := i+1
    let raw := digitPolynomial cap lanes d
    let remainder :=
      if root < cap/d then
        positiveDigitProduct 5 d * (periodic 18 d (cap/d-root) <<< (40*d*(root+1)))
      else 0
    sum + raw + remainder) 0

private def isRecord (cap root peak : Nat) : Bool :=
  let sums := packedScores cap root
  let masks := (periodic 18 1 (cap-1)) <<< 40
  let shifted := sums + ((1 <<< 39) - peak) * masks
  decide (sums >>> (40*cap) = peak) && decide (shifted &&& (masks <<< 39) = 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
#time example : isRecord 99998 316 78735 = true := by decide +kernel
