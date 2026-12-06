import OMAStatements.S_mo_151173

private abbrev ExpectedState := List ℤ × List ℤ

private abbrev expectedDot (a g : List ℤ) : ℤ :=
  (List.zipWith (fun x y => x * y) a g).sum

private abbrev expectedNext (s : ExpectedState) (b : Bool) : ℤ :=
  let sign : ℤ := if b then 1 else -1
  ((s.1.length + 1 : ℕ) : ℤ) * sign - expectedDot s.1 s.2

private abbrev expectedAdvance (s : ExpectedState) (b : Bool) : ExpectedState :=
  ((if b then (1 : ℤ) else -1) :: s.1, s.2 ++ [expectedNext s b])

private abbrev expectedRow (w : List Bool) : ExpectedState :=
  w.foldr (fun b t => expectedAdvance t b) ([], [])

private abbrev expectedPermitted (s : ExpectedState) : Bool :=
  let n := s.1.length
  let g := s.2.getLastD 0
  if n == 1 || n == 7 || n == 11 || n == 13 then g == 1
  else if n == 17 then g == -33 || g == 1 || g == 35
  else true

private abbrev expectedCompatible (w : List Bool) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun b tail ok => ok && expectedPermitted (expectedAdvance (expectedRow tail) b)) w

def W845Expected : Prop :=
    ∀ (w : List Bool), w.length = 18 → expectedCompatible w = true →
      ∀ b : Bool, (-113 : ℤ) ≤ expectedNext (expectedRow w) b
