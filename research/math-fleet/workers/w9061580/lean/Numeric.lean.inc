namespace Fleet107

/-- Sixteen 16-bit clause indices are packed per table entry. -/
def dictAt (d : Array Nat) (k : Nat) : Nat :=
  (d[k / 16]?.getD 0 >>> (16 * (k % 16))) % 65536

/-- All four tags end in a bounded clause index and consume at least nine bits. -/
def parentWord (d : Array Nat) (x : Nat) : Nat × Nat :=
  if x % 2 = 0 then (dictAt d (320 + (x >>> 1) % 2048), x >>> 12)
  else if x % 4 = 1 then ((x >>> 2) % 32768, x >>> 17)
  else if x % 8 = 3 then (dictAt d ((x >>> 3) % 64), x >>> 9)
  else (dictAt d (64 + (x >>> 3) % 256), x >>> 11)

def numParents (d : Array Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, x =>
    if x ≤ 1 then [] else
      let (i, rest) := parentWord d x
      i :: numParents d k rest

def numWeak : Nat → Nat → Clause → Clause × Nat
  | 0, x, c => (c, x)
  | k+1, x, c =>
    let t := x % 2048
    let bit := (1 : Nat) <<< (t / 2)
    let c' : Clause := if t % 2 = 0 then ⟨c.pos ||| bit, c.neg⟩ else ⟨c.pos, c.neg ||| bit⟩
    numWeak k (x >>> 11) c'

def numStep (d : Array Nat) (x : Nat) : Step :=
  let (weak, rest) := numWeak (x % 16) (x >>> 4) empty
  let p := numParents d 256 rest
  ⟨p.headD 0, p.tail, weak⟩

def replayNumerals (d : Array Nat) (db : Array Clause) : List (List Nat) → Array Clause
  | [] => db
  | ns :: more => replayNumerals d (replay db (ns.map (numStep d))) more

theorem valid_numerals {v} (d : Array Nat) (bs : List (List Nat)) (db : Array Clause)
    (hd : Valid v db) : Valid v (replayNumerals d db bs) := by
  induction bs generalizing db with
  | nil => exact hd
  | cons block more ih => exact ih _ (valid_replay _ _ hd)

theorem unsat_of_numerals {v} (d : Array Nat) (bs : List (List Nat)) (db : Array Clause)
    (id : Nat) (h : readClause (replayNumerals d db bs) id = empty) : ¬ Valid v db := by
  intro hd
  exact no_empty (h ▸ holds_read (valid_numerals d bs db hd) id)

end Fleet107
