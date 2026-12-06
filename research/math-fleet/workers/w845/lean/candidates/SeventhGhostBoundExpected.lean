import OMAStatements.S_mo_151173

private abbrev ExpectedState := List ℤ × List ℤ

private def expectedDot : List ℤ → List ℤ → ℤ
  | a :: as, g :: gs => a * g + expectedDot as gs
  | _, _ => 0

private def expectedNext (s : ExpectedState) (b : Bool) : ℤ :=
  let sign : ℤ := if b then 1 else -1
  ((s.1.length + 1 : ℕ) : ℤ) * sign - expectedDot s.1 s.2

private def expectedAdvance (s : ExpectedState) (b : Bool) : ExpectedState :=
  ((if b then (1 : ℤ) else -1) :: s.1, s.2 ++ [expectedNext s b])

private def expectedRow : List Bool → ExpectedState
  | [] => ([], [])
  | b :: w => expectedAdvance (expectedRow w) b

private def expectedPermitted (s : ExpectedState) : Bool :=
  let n := s.1.length
  let g := s.2.getLastD 0
  if n == 1 || n == 7 || n == 11 || n == 13 then g == 1
  else if n == 17 then g == -33 || g == 1 || g == 35
  else true

private def expectedCompatible : List Bool → Bool
  | [] => true
  | b :: w => expectedCompatible w && expectedPermitted (expectedAdvance (expectedRow w) b)

def W845Expected : Prop :=
    ∀ (w : List Bool), w.length = 18 → expectedCompatible w = true →
      ∀ b : Bool, (-113 : ℤ) ≤ expectedNext (expectedRow w) b
