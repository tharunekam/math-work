import Std

namespace PentominoSignedNine

abbrev Point := Nat × Nat

def sign (i : Nat) : Int := if i % 2 = 0 then 1 else -1

def stripe (i : Nat) : Int :=
  if i % 3 = 0 then 1 else if i % 3 = 1 then -1 else 0

def weight (p : Point) : Int :=
  sign p.1 * stripe p.2 + sign p.2 * stripe p.1

inductive PairType | horizontal | vertical | crossHorizontal | crossVertical

def coords : PairType → Point × Point
  | .horizontal => ((0,0),(0,2))
  | .vertical => ((0,0),(2,0))
  | .crossHorizontal => ((0,3),(3,2))
  | .crossVertical => ((2,3),(3,0))

/-- Reflected coordinates reduced modulo six, for side lengths one modulo six. -/
def axis (flip : Bool) (i : Nat) := if flip then (6-i%6)%6 else i%6

def image (s t : Bool) (p : Point) : Point := (axis s p.1,axis t p.2)

def pairWeight (s t : Bool) (p : PairType) : Int :=
  weight (image s t (coords p).1) + weight (image s t (coords p).2)

theorem unit_lower (i j : Nat) : -1 ≤ sign i * stripe j := by
  unfold sign stripe
  split <;> split <;> (try split) <;> decide

theorem lone_lower (x : Point) : -2 ≤ weight x := by
  unfold weight
  have a := unit_lower x.1 x.2
  have b := unit_lower x.2 x.1
  omega

theorem nw_lower (p : PairType) : 1 ≤ pairWeight false false p := by
  cases p <;> decide +kernel

theorem ne_lower (p : PairType) : 1 ≤ pairWeight false true p := by
  cases p <;> decide +kernel

theorem sw_lower (p : PairType) : 1 ≤ pairWeight true false p := by
  cases p <;> decide +kernel

theorem se_weight (p : PairType) : pairWeight true true p = 2 := by
  cases p <;> decide +kernel

/-- Four classified double corners and one other hole violate the required
signed board identity when the side length is one modulo six. -/
theorem no_four_doubles (a b c d : PairType) (extra : Point)
    (signed_board : pairWeight false false a + pairWeight false true b +
      pairWeight true false c + pairWeight true true d + weight extra = 2) : False := by
  have nw := nw_lower a
  have ne := ne_lower b
  have sw := sw_lower c
  have se := se_weight d
  have one := lone_lower extra
  omega

theorem actual_axis {n i : Nat} (side : n%6 = 1) (inside : i < n) (b : Bool) :
    (if b then n-1-i else i)%6 = axis b i := by
  cases b <;> simp [axis] <;> omega

theorem weight_period (p : Point) : weight (p.1 % 6,p.2 % 6) = weight p := by
  have two (i : Nat) : (i%6)%2 = i%2 := Nat.mod_mod_of_dvd i (by decide : 2 ∣ 6)
  have three (i : Nat) : (i%6)%3 = i%3 := Nat.mod_mod_of_dvd i (by decide : 3 ∣ 6)
  simp [weight,sign,stripe,two,three]

end PentominoSignedNine

#print axioms PentominoSignedNine.no_four_doubles
#print axioms PentominoSignedNine.actual_axis
