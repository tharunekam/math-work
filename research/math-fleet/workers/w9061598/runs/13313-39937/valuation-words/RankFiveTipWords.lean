import Std

namespace E1052RankFiveTips

/-- Each simple low divisor can enter the cofactor at most once. -/
def products : List Nat → List Nat
  | [] => [1]
  | p :: remain =>
    let xs := products remain
    xs ++ xs.map (fun d => p*d)

def step (x : Nat) : Nat := x*x % (2^66)
def ok (ds : List Nat) (cap x : Nat) : Bool :=
  ds.all fun d => decide ((((x+3)/4 + d) % (2^(cap+1))) ≠ 0)
def scan (ds : List Nat) (cap : Nat) : Nat → Nat → Bool
  | 0, x => (step x == x) && ok ds cap x
  | n+1, x => ok ds cap x && scan ds cap n (step x)

def orbit (x : Nat) : Nat → Nat
  | 0 => x
  | v+1 => orbit (step x) v

theorem all_indices {ds : List Nat} {cap n x : Nat} (h : scan ds cap n x = true) :
    ∀ v, ok ds cap (orbit x v) = true := by
  induction n generalizing x with
  | zero =>
    have pair : step x = x ∧ ok ds cap x = true := by simpa [scan] using h
    intro v
    induction v with
    | zero => exact pair.2
    | succ v ih => simpa [orbit, pair.1] using ih
  | succ n ih =>
    have pair : ok ds cap x = true ∧ scan ds cap n (step x) = true := by
      simpa [scan] using h
    intro v
    cases v with
    | zero => exact pair.1
    | succ v => exact ih pair.2 v

def first : List Nat := [79873, 524287, 852031, 1039917313, 141928988671, 1099376361463]
def second : List Nat := [223, 852031, 1048447, 1039917313, 83752751101, 397156531711, 1451917058047]
def third : List Nat := [852031, 1048447, 1039917313, 83752751101, 397156531711, 1167320809471]
def F : Nat := 1238926361552897
def P : Nat := 93461639715357977769163558199606896584051237541638188580280321

set_option maxHeartbeats 12000000 in
theorem first_caps : scan (products first) 20 66 (F%2^66) = true ∧
    scan (products first) 21 66 (P%2^66) = true := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem second_caps : scan (products second) 14 66 (F%2^66) = true ∧
    scan (products second) 15 66 (P%2^66) = true := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem third_caps : scan (products third) 19 66 (F%2^66) = true ∧
    scan (products third) 18 66 (P%2^66) = true := by decide +kernel

end E1052RankFiveTips
