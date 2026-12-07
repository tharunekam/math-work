private def readAux : Nat → Nat → Nat × Nat
  | 0, word => (0,word)
  | n+1, word =>
    let b := word % 256
    let tail := word / 256
    if b < 128 then (b,tail) else
      let r := readAux n tail
      (b % 128 + 128*r.1,r.2)
private def readNat (word : Nat) := readAux 32 word
private def takeN : Nat → Nat → List Nat × Nat
  | 0, word => ([],word)
  | n+1, word =>
    let r := readNat word
    let tail := takeN n r.2
    (r.1 :: tail.1,tail.2)
