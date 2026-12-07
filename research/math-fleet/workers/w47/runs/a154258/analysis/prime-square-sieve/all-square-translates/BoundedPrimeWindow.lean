module
prelude
public import FiniteSunUpper
public import PrimeSquareGap

@[expose] public section
namespace SunA154258.BoundedPrimeWindow
open FiniteUpper

/-- A cell certifies that any eligible odd residual strictly inside the two
endpoints has a proper divisor. -/
def cell (n lower upper i j x y d : Nat) : Bool :=
  let p:=n-x-y^2
  decide (1<i → 1<j → (x%2=1 ∨ y%2=1) → lower<p → p<upper → p%2=1 →
    1<d ∧ d<p ∧ p%d=0)

theorem from_cells (n lower upper rows cols : Nat)
    (rb : n-lower<value rows) (cb : n-lower<value cols*value cols)
    (table : ∀ i : Fin rows, ∀ j : Fin cols,
      ∃ d, cell n lower upper i.val j.val (value i.val) (value j.val) d=true)
    (p i j : Nat) (hi : 1<i) (hj : 1<j) (hp : p%2=1) (prime : PrimeSquareGap.Prime p)
    (par : value i%2=1 ∨ value j%2=1) (sum : p+value i+(value j)^2=n) (top : p<upper) : p≤lower := by
  by_cases hg : lower<p
  · have ir : i<rows := by
      by_cases h : rows≤i
      · have q:=monotone h
        omega
      · omega
    have jc : j<cols := by
      by_cases h : cols≤j
      · have q:=Nat.mul_le_mul (monotone h) (monotone h)
        rw [Nat.pow_two] at sum
        omega
      · omega
    obtain ⟨d,ok⟩ := table ⟨i,ir⟩ ⟨j,jc⟩
    simp only [cell,decide_eq_true_eq] at ok
    have eq : n-value i-(value j)^2=p := by omega
    rw [eq] at ok
    obtain ⟨dl,dh,divides⟩ := ok hi hj par hg top hp
    rcases prime.2 _ (Nat.dvd_of_mod_eq_zero divides) with one | self <;> omega
  · omega

#print axioms from_cells
end SunA154258.BoundedPrimeWindow
