import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic

namespace A154258.SevenGrid

inductive SearchTree where
  | nil
  | node (left : SearchTree) (value : ℕ) (right : SearchTree)

def present : SearchTree → ℕ → Bool
  | .nil, _ => false
  | .node l v r, x => if x < v then present l x else if v < x then present r x else true

def allWindow (lo hi : ℕ) (test : ℕ → Bool) : SearchTree → Bool
  | .nil => true
  | .node l v r =>
    (if lo < v then allWindow lo hi test l else true) &&
    ((if lo ≤ v ∧ v ≤ hi then test v else true) &&
     (if v < hi then allWindow lo hi test r else true))

theorem window_sound {tree : SearchTree} {lo hi x : ℕ} {test : ℕ → Bool}
    (all : allWindow lo hi test tree = true) (hit : present tree x = true)
    (low : lo ≤ x) (high : x ≤ hi) : test x = true := by
  induction tree with
  | nil => simp [present] at hit
  | node l v r il ir =>
    change (_ && (_ && _)) = true at all
    simp only [Bool.and_eq_true] at all
    by_cases left : x < v
    · apply il
      · simpa only [if_pos (show lo < v by omega)] using all.1
      · simpa only [present, if_pos left] using hit
    · by_cases right : v < x
      · apply ir
        · simpa only [if_pos (show v < hi by omega)] using all.2.2
        · simpa only [present, if_neg left, if_pos right] using hit
      · have eq : x = v := by omega
        subst x
        simpa only [if_pos (And.intro low high)] using all.2.1

def windowHit (tree : SearchTree) (lo hi : ℕ) : Bool :=
  !allWindow lo hi (fun _ => false) tree

theorem windowHit_of_present {tree : SearchTree} {lo hi x : ℕ}
    (hit : present tree x = true) (low : lo ≤ x) (high : x ≤ hi) :
    windowHit tree lo hi = true := by
  unfold windowHit
  cases h : allWindow lo hi (fun _ => false) tree with
  | false => rfl
  | true => have bad := window_sound h hit low high; contradiction

def interpolate (y z j : ℕ) : ℕ := y + j * (z - y) / 6

def near (tree : SearchTree) (y z j : ℕ) : Bool :=
  windowHit tree (interpolate y z j - 8) (interpolate y z j + 8)

def startOK (tree : SearchTree) (y : ℕ) : Bool :=
  allWindow (y+299992) (y+486008)
    (fun z => !(near tree y z 1 && near tree y z 2 && near tree y z 3)) tree

def Within (y z j v : ℕ) : Prop :=
  interpolate y z j - 8 ≤ v ∧ v ≤ interpolate y z j + 8

theorem excluded {tree : SearchTree} {y z u v w : ℕ}
    (start : startOK tree y = true)
    (hz : present tree z = true) (lo : y + 299992 ≤ z) (hi : z ≤ y + 486008)
    (hu : present tree u = true) (hv : present tree v = true) (hw : present tree w = true)
    (a : Within y z 1 u) (b : Within y z 2 v) (c : Within y z 3 w) : False := by
  have zz := window_sound start hz lo hi
  have one : near tree y z 1 = true := windowHit_of_present hu a.1 a.2
  have two : near tree y z 2 = true := windowHit_of_present hv b.1 b.2
  have three : near tree y z 3 = true := windowHit_of_present hw c.1 c.2
  change (!(near tree y z 1 && near tree y z 2 && near tree y z 3)) = true at zz
  simp [one,two,three] at zz

/-- Code zero deletes the term. Code i>0 represents φ^(i−39). -/
def coeff (i : ℕ) : ℤ × ℤ :=
  if i = 0 then (0,0) else if i = 39 then (1,0) else if 39 < i then
    (Nat.fastFib (i-40), Nat.fastFib (i-39))
  else
    let k := 39-i
    let sign : ℤ := if k%2=0 then 1 else -1
    (sign*(Nat.fastFib (k+1) : ℤ), -sign*(Nat.fastFib k : ℤ))

def denom : ℤ := 2^309
def phiNumerator : ℤ := 1687548644359948763318311423224838104450265918311579358859069370519082815588310550322392758863

def grid (i j : ℕ) : ℕ :=
  let (a,b) := coeff i
  let (c,d) := coeff j
  let u := 2*b-a+c
  let v := 2*a+b+d
  ((10000*(denom*u+phiNumerator*v))/denom).toNat

def allowed (ph i j : ℕ) : Bool :=
  (j == 0 || (j+ph+3)%2 == 0) &&
  (i == 0 || j == 0 || (i+ph+3)%3 != 0 || (j+ph+3)%6 != 0)

def labelOK (tree : SearchTree) (ph i j : ℕ) : Bool :=
  !allowed ph i j || present tree (grid i j)

def GridPoint (ph x : ℕ) : Prop :=
  ∃ i j : Fin 300, allowed ph i.val j.val = true ∧ grid i.val j.val = x

#print axioms window_sound
#print axioms excluded
end A154258.SevenGrid
