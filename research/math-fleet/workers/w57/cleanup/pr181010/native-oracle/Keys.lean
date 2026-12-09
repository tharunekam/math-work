namespace AlspachOracle

def foldRange (emit : Nat → List Nat → List Nat) : Nat → List Nat → List Nat
  | Nat.zero, rest => rest
  | Nat.succ k, rest => foldRange emit k (emit k rest)

/-- Each field is below 128 on the three orders. -/
def keyCode (t f p k : Nat) : Nat :=
  Nat.add k (Nat.mul 128 (Nat.add p (Nat.mul 128 (Nat.add f (Nat.mul 128 t)))))

def shapeKeys (n : Nat) : List Nat :=
  let budget := Nat.div (Nat.mul n (Nat.sub n 2)) 2
  foldRange (fun t restT =>
    foldRange (fun f restF =>
      foldRange (fun k restK =>
        let base := Nat.add n (Nat.add (Nat.mul 3 t) (Nat.add (Nat.mul 4 f) k))
        let p := Nat.div (Nat.sub budget base) 5
        let kOK := Bool.or (Nat.beq k 0) (Nat.ble 6 k)
        let fOK := Bool.or (Bool.not (Nat.beq n 24)) (Nat.ble 2 f)
        let sumOK := Nat.beq (Nat.add base (Nat.mul 5 p)) budget
        match Bool.and kOK (Bool.and fOK (Bool.and (Nat.ble 3 p) sumOK)) with
        | true => List.cons (keyCode t f p k) restK
        | false => restK) (Nat.sub n 4) restF)
      (Nat.succ (Nat.div (Nat.sub n 6) 2)) restT)
    (Nat.succ (Nat.div (Nat.sub n 10) 3)) List.nil

end AlspachOracle
