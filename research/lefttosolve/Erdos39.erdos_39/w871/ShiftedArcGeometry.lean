module
prelude
public import Init.ByCases
public import Init.RCases
public import Init.Omega
public import Init.Data.Int.DivMod.Lemmas
public import Init.Data.Int.Pow
public import Init.Data.Fin.Basic

public section

namespace Erdos39.ShiftedArcGeometry

@[expose] def digit (p u i : Int) : Int := (i*i - u) % p

@[expose] def mark (c p u i : Int) : Int := c*i + digit p u i

/-- The residue shift cancels from successive square increments. -/
theorem adjacent_congr (p u i : Int) :
    (digit p u (i+1) - digit p u i) % p = (2*i+1) % p := by
  unfold digit
  rw [Int.emod_sub_emod, Int.sub_emod_emod]
  congr 1
  simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
  omega

private theorem one_wrap {x p : Int} (hx : 0 ≤ x) (h : x < 2*p) :
    x % p = x ∨ x % p = x-p := by
  by_cases h' : x<p
  · exact Or.inl (Int.emod_eq_of_lt hx h')
  · have hw := Int.emod_eq_of_lt (a:=x-p) (b:=p) (by omega) (by omega)
    rw [Int.sub_emod_right] at hw
    exact Or.inr hw

/-- Odd modulus suffices to recover the rank from an adjacent square increment. -/
theorem rank_from_increment {p i j : Int} (hp : p % 2 = 1)
    (hi : 0 ≤ i) (hip : i < p) (hj : 0 ≤ j) (hjp : j < p)
    (he : (2*i+1) % p = (2*j+1) % p) : i = j := by
  rcases one_wrap (p:=p) (x:=2*i+1) (by omega) (by omega) with h|h <;>
    rcases one_wrap (p:=p) (x:=2*j+1) (by omega) (by omega) with k|k <;> omega

/-- A bad adjacency at physical rank i and arc origin u with decrement d. -/
structure Decrement (p w d : Int) where
  i : Int
  u : Int
  rank_nonneg : 0 ≤ i
  successor_lt : i+1 < p
  origin_nonneg : 0 ≤ u
  origin_lt : u < p
  before_lt : digit p u i < w
  fall : digit p u i = digit p u (i+1) + d

/-- A decrement of size d injects its feasible (rank, origin) pairs into w-d slots. -/
def slot {p w d : Int} (e : Decrement p w d) : Fin (w-d).toNat := by
  have hp : p ≠ 0 := by have := e.rank_nonneg; have := e.successor_lt; omega
  have hz := Int.emod_nonneg ((e.i+1)*(e.i+1)-e.u) hp
  change 0 ≤ digit p e.u (e.i+1) at hz
  have := e.fall
  have := e.before_lt
  exact ⟨(digit p e.u (e.i+1)).toNat, by omega⟩

theorem slot_injective {p w d : Int} (hp : p % 2 = 1)
    (a b : Decrement p w d) (he : slot a = slot b) : a=b := by
  have hp0 : p ≠ 0 := by omega
  have za := Int.emod_nonneg ((a.i+1)*(a.i+1)-a.u) hp0
  have zb := Int.emod_nonneg ((b.i+1)*(b.i+1)-b.u) hp0
  change 0 ≤ digit p a.u (a.i+1) at za
  change 0 ≤ digit p b.u (b.i+1) at zb
  have hz := congrArg Fin.val he
  change (digit p a.u (a.i+1)).toNat = (digit p b.u (b.i+1)).toNat at hz
  have hslot : digit p a.u (a.i+1) = digit p b.u (b.i+1) := by omega
  have hdiff : digit p a.u (a.i+1) - digit p a.u a.i =
      digit p b.u (b.i+1) - digit p b.u b.i := by have := a.fall; have := b.fall; omega
  have hincr := congrArg (fun q : Int => q % p) hdiff
  change (_-_) % p = (_-_) % p at hincr
  rw [adjacent_congr, adjacent_congr] at hincr
  have hi : a.i=b.i := rank_from_increment hp a.rank_nonneg (by have := a.successor_lt; omega)
    b.rank_nonneg (by have := b.successor_lt; omega) hincr
  rw [hi] at hslot
  unfold digit at hslot
  have hu := (Int.emod_sub_cancel_left ((b.i+1)*(b.i+1))).mp hslot
  rw [Int.emod_eq_of_lt a.origin_nonneg a.origin_lt,
      Int.emod_eq_of_lt b.origin_nonneg b.origin_lt] at hu
  cases a
  cases b
  cases hi
  cases hu
  rfl

/-- Selected ranks two or more apart have mark gap greater than W. -/
theorem separated_ranks {c p u i j h W : Int} (hc : 0 ≤ c) (hp : 0 < p)
    (hij : i+2 ≤ j) (hi : digit p u i < h) (hgap : W < 2*c-(h-1)) :
    W < mark c p u j - mark c p u i := by
  have hj := Int.emod_nonneg (j*j-u) (show p ≠ 0 by omega)
  change 0 ≤ digit p u j at hj
  have hmul := Int.mul_le_mul_of_nonneg_left hij hc
  rw [Int.mul_add] at hmul
  unfold mark
  omega

/-- A forbidden physical gap at consecutive ranks forces exactly the low-digit
decrement range used in the terminal edge budget. -/
theorem forbidden_adjacent {c p u i w W : Int} (hp : 0 < p)
    (hi : digit p u i < w) (hg : mark c p u (i+1) - mark c p u i ≤ W) :
    c-W ≤ digit p u i - digit p u (i+1) ∧ digit p u i - digit p u (i+1) < w := by
  have hz := Int.emod_nonneg ((i+1)*(i+1)-u) (show p ≠ 0 by omega)
  change 0 ≤ digit p u (i+1) at hz
  unfold mark at hg
  rw [Int.mul_add, Int.mul_one] at hg
  omega

end Erdos39.ShiftedArcGeometry
