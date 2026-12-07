/-- Test the two possible progressions through a moving matching pair. -/
def edge (fixed q u v : Nat) : Option Nat :=
  let x := 4*u+q
  let y := 4*v+2+q
  let lo := min x y
  let hi := max x y
  let d := (hi-lo)/2
  if !fixed.testBit (lo+d) then none
  else if d ≤ lo ∧ fixed.testBit (lo-d) = true then some (32*(lo-d)+d)
  else if hi+d < 45 ∧ fixed.testBit (hi+d) = true then some (32*lo+d)
  else none

def crossGraph (fixed q l r : Nat) : List (List (Nat × Nat)) :=
  (List.range l).map fun u => (List.range r).filterMap fun v =>
    (edge fixed q u v).map fun witness => (v,witness)

def matchingGroups (q r : Nat) (oddDegree : Nat → Nat) :
    List (List (Nat × Nat)) → Nat → Nat → Nat → Nat → List (Nat × Nat)
  | [], _, _, used, _ =>
    ((List.range r).filter fun v => !used.testBit v).map fun v => (2*oddDegree v,4096+4*v+2+q)
  | row :: tail, u, missing, used, rank =>
    if missing.testBit u then
      (2*row.length,4096+4*u+q) :: matchingGroups q r oddDegree tail (u+1) missing used rank
    else
      let available := row.filter (fun v => !used.testBit v.1)
      let n := available.length
      let (v,witness) := available[rank%n]!
      (row.length+oddDegree v,witness) ::
        matchingGroups q r oddDegree tail (u+1) missing (used ||| 2^v) (rank/n)

def packedProgram (p word missing rank : Nat) : Nat :=
  let q := 1-p
  let m := 22+p
  let g := crossGraph (spread word p (23-p)) q ((m+1)/2) (m/2)
  let degrees := (List.range (m/2)).map fun v =>
    g.countP (fun row => row.any (fun pair => pair.1 == v))
  let groups := matchingGroups q (m/2) (fun v => degrees[v]!) g 0 missing 0 rank
  (groups.mergeSort (fun a b => decide (b.1 ≤ a.1))).foldr (fun entry more => entry.2 + 8192*more) 0

def trailingZeros : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, w => if w % 2 = 1 then 0 else trailingZeros fuel (w >>> 1) + 1

def gamma (s : Nat) : Nat × Nat :=
  let k := trailingZeros 48 s
  let rest := s >>> (k+1)
  (2^k + rest%2^k, rest >>> k)

/-- Recover missing matching vertices from their rank among subsets of equal size. -/
def missingBits : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, k, rank =>
    if k=0 then 0
    else let pivot := Nat.choose n k
         if pivot ≤ rank then 2^n + missingBits n (k-1) (rank-pivot)
         else missingBits n k rank

def unpackProfiles (p : Nat) : Nat → Nat → Nat → List Profile
  | 0, _, _ => []
  | rows+1, prior, s =>
    let l := (23+p)/2
    let r := (22+p)/2
    let (delta, s₁) := gamma s
    let after := prior+delta
    let word := after-1
    let (extra, s₂) := gamma s₁
    let missingCount := extra-1+(l-r)
    let choices := Nat.choose l missingCount
    let width := if choices ≤ 1 then 0 else (choices-1).log2+1
    let missing := missingBits l missingCount (s₂ % 2^width)
    let (encoded, rest) := gamma (s₂ >>> width)
    ⟨word, packedProgram p word missing (encoded-1)⟩ :: unpackProfiles p rows after rest

structure Checked (p t : Nat) where
  rows : List Profile
  safe : Family p t rows

def packet {p t : Nat} (rows : List Profile) (pass : rows.all (Profile.accepts p t) = true) : Checked p t :=
  ⟨rows, List.all_eq_true.mp pass⟩

def collectPackets {p t : Nat} : List (Checked p t) → List Profile
  | [] => []
  | h :: rest => h.rows ++ collectPackets rest

theorem checkedPackets {p t : Nat} : ∀ packs : List (Checked p t), Family p t (collectPackets packs)
  | [] => by intro r mem; cases mem
  | h :: rest => appendFamilies h.safe (checkedPackets rest)
