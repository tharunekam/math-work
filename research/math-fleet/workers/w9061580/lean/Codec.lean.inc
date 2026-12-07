namespace Fleet107

def sixBits (c : Char) : Nat :=
  let n := c.toNat
  if 65 ≤ n && n ≤ 90 then n - 65 else
  if 97 ≤ n && n ≤ 122 then n - 71 else
  if 48 ≤ n && n ≤ 57 then n + 4 else
  if n = 43 then 62 else 63

def unpack64 : List Char → List Nat
  | a :: b :: c :: d :: cs =>
      let x := sixBits a
      let y := sixBits b
      let z := sixBits c
      let w := sixBits d
      (4*x + y/16) ::
        (if c = '=' then [] else (16*(y%16) + z/4) ::
          (if d = '=' then [] else (64*(z%4) + w) :: unpack64 cs))
  | _ => []

def readWords : Nat → List Nat → List Nat × List Nat
  | k+1, a :: b :: bs =>
    let (vs, tail) := readWords k bs
    (a + 256*b :: vs, tail)
  | _, bs => ([], bs)

def addLiteral (c : Clause) (t : Nat) : Clause :=
  let bit := 2 ^ (t / 2)
  if t % 2 = 0 then ⟨c.pos ||| bit, c.neg⟩ else ⟨c.pos, c.neg ||| bit⟩

def records : Nat → List Nat → List Step
  | fuel+1, p :: w :: bs =>
    let (parents, rest) := readWords p bs
    let (weak, more) := readWords w rest
    { first := parents.headD 0, rest := parents.tail, weaken := weak.foldl addLiteral empty } ::
      records fuel more
  | _, _ => []

def fromBlock (text : String) := records 256 (unpack64 text.toList)

def replayBlocks (db : Array Clause) : List String → Array Clause
  | [] => db
  | text :: ts => replayBlocks (replay db (fromBlock text)) ts

theorem valid_blocks {v} (blocks : List String) (db : Array Clause) (hd : Valid v db) :
    Valid v (replayBlocks db blocks) := by
  induction blocks generalizing db with
  | nil => exact hd
  | cons text ts ih => exact ih _ (valid_replay _ _ hd)

def accepted (db : Array Clause) (blocks : List String) (id : Nat) :=
  readClause (replayBlocks db blocks) id == empty

theorem unsat_of_accepted {v} (db : Array Clause) (blocks : List String)
    (id : Nat) (h : readClause (replayBlocks db blocks) id = empty) : ¬ Valid v db := by
  intro hd
  exact no_empty (h ▸ holds_read (valid_blocks blocks db hd) id)

end Fleet107
