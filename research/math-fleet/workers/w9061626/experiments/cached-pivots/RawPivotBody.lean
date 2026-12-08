structure Test where
  scale : Nat
  modulus : Nat
  inverse : Nat
  period : Nat
  word : Nat

abbrev Point := Nat × Int

def pair (p q : Nat) (d : Int) : Test :=
  let word := parameters q >>> (30 * (d + 35).toNat)
  let scale := word % 1024
  let modulus := (word >>> 10) % 1024
  let inverse := (word >>> 20) % 1024
  let (t, packed) := rankTable p modulus
  ⟨scale, modulus, inverse, t, packed⟩

def fits (c : Nat) (prior : List (Nat × Nat)) : List Test → Bool
  | [] => true
  | a :: tail =>
    if a.period = 0 then fits c prior tail else
    let r := (a.inverse * ((c / a.scale) % a.modulus)) % a.modulus
    let inverseRank := (a.word >>> (11 * r)) % 2048
    if inverseRank < a.period then
      let e := (a.period - inverseRank) % a.period
      prior.all (fun (t, f) =>
        let g := t.gcd a.period
        f % g == e % g) && fits c ((a.period,e) :: prior) tail
    else false

def dead (state : List Point) (len : Nat) (pivot : Point) : Bool :=
  let others := state.filter (fun z => z.1 != pivot.1)
  let tests := others.map (fun z => pair pivot.1 z.1 (pivot.2-z.2))
  let known := tests.foldl (fun n t => n*t.scale) 1
  let low := state.foldl (fun low z => min low z.2) pivot.2
  let high := state.foldl (fun high z => max high z.2) pivot.2
  let gap := 35 - min (pivot.2-low).toNat (high-pivot.2).toNat
  (options len gap).all (fun u => !(fits (known*u) [] tests))

def valid (state : List Point) (x : Int) : Bool :=
  state.all (fun z => x != z.2 && (x-z.2).natAbs < 36)

def positions : List Int := (List.range 71).map fun n => (n : Int)-35

def children (f : List Point → Nat → Option Nat) (p : Nat) (s : List Point) :
    List Int → Nat → Option Nat
  | [], code => some code
  | x :: xs, code =>
    if valid s x then
      match f ((p,x)::s) code with
      | some next => children f p s xs next
      | none => none
    else children f p s xs code

def node : List Nat → Nat → List Point → Nat → Option Nat
  | [],len,s,code =>
    match s[code%16-1]? with
    | none => none
    | some pivot => if code % 16 != 0 && dead s len pivot then some (code/16) else none
  | p::ps,len,s,code =>
    if code%16=0 then children (node ps (len+1)) p s positions (code/16)
    else match s[code%16-1]? with
      | none => none
      | some pivot => if dead s len pivot then some (code/16) else none

def oneRoot (i j code : Nat) : Bool :=
  let seed : List Point := [(3,(i:Int)-35),(2,0)]
  let x : Int := (j:Int)-35
  if valid seed x then node [11,13,5,7,17,19,29,31] 3 ((23,x) :: seed) code == some 0
  else code == 0
