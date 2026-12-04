namespace W40Infer

private def literal (wire slot : Nat) : Nat := (wire >>> (12 * slot)) &&& 4095
private def coord (literal : Nat) : Nat := W40Dense.forward (literal / 2 - 1)
private def low (x : Nat) : Nat := x &&& 15
private def mid (x : Nat) : Nat := (x >>> 4) &&& 15
private def high (x : Nat) : Nat := (x >>> 8) &&& 15

private def rule (tag a b c d e f flag : Nat) : Nat :=
  tag + (a <<< 4) + (b <<< 8) + (c <<< 12) + (d <<< 16) +
    (e <<< 20) + (f <<< 24) + (flag <<< 28)

def geometry (wire : Nat) : Nat :=
  let u := literal wire 0
  let v := literal wire 1
  let w := literal wire 2
  let z := literal wire 3
  let i := coord u
  let a := high i
  let b := mid i
  let c := low i
  let sign := u &&& 1
  if v == 0 then rule 9 a b c 0 0 0 sign
  else if i >= 4096 then
    rule (if a == 3 then 7 else 8) b c 0 0 0 0 0
  else if w == 0 then rule 3 a b c 0 0 0 0
  else
    let j := coord v
    let k := coord w
    let d := low j
    if z != 0 then
      let t := coord z
      if t >= 4096 then rule 6 a b c d (low k) 0 0
      else rule 2 a b c d (low k) (low t) 0
    else if k >= 4096 then rule (4 + sign) a b c d 0 0 0
    else if (v &&& 1) == sign then rule 1 a b c d (low k) 0 0
    else
      let slot := if high k == a then 0 else if mid j == b then 1 else if c == d then 3 else 2
      let flag := slot + 4 * (v &&& 1)
      if slot == 3 then rule 0 a b (mid j) d 0 0 flag
      else rule 0 a b c d 0 0 flag

end W40Infer
