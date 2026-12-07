module
prelude
public import TwoLiftGap

public section

namespace Erdos39.TwoLiftSmallWindow

open Erdos39.TwoLiftGap

private theorem digit_nonnegative (p u i : Int) (hp : 0<p) : 0≤low p u i :=
  Int.emod_nonneg _ (by omega)

private theorem step_congr (p u i : Int) :
    (low p u (i+1)-low p u i)%(2*p)=(8*i+5)%(2*p) := by
  unfold low
  rw [Int.emod_sub_emod, Int.sub_emod_emod]
  congr 1
  simp only [polynomial, Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
  omega

/-- A short physical window starts before the derivative reaches the possible
wrapped negative increments. Two eligible neighbors have their ordinary
polynomial increment exactly, without a modular wrap. -/
theorem adjacent_exact {p w u i : Int} (hp : 0<p) (hw : w≤2*p)
    (h₀ : 0≤8*i+5) (h₁ : 8*i+5<2*p-(w-1))
    (ha : low p u i<w) (hb : low p u (i+1)<w) :
    low p u (i+1)-low p u i = 8*i+5 := by
  let z := low p u (i+1)-low p u i
  have he : z%(2*p)=(8*i+5)%(2*p) := step_congr _ _ _
  have hza := digit_nonnegative p u i hp
  have hzb := digit_nonnegative p u (i+1) hp
  have hz : -w<z ∧ z<w := by dsimp [z]; omega
  rw [Int.emod_eq_of_lt h₀ (by omega)] at he
  by_cases hn : 0≤z
  · rw [Int.emod_eq_of_lt hn (by omega)] at he
    exact he
  · have ht := Int.emod_eq_of_lt (a:=z+2*p) (b:=2*p) (by omega) (by omega)
    rw [Int.add_emod_right, he] at ht
    omega

/-- Two eligible marks in increasing physical positions inherit this exact
upper span estimate from the physical window, independently of the arc origin. -/
theorem span_bound {p c w u lo hi i j : Int} (hp : 0<p) (hc : 0≤c)
    (hlo : lo≤i) (hhi : j≤hi) (hb : low p u j<w) :
    mark c p u j-mark c p u i ≤ c*(hi-lo)+w-1 := by
  have hgain := Int.mul_le_mul_of_nonneg_left (show j-i≤hi-lo by omega) hc
  rw [Int.mul_sub c j i] at hgain
  have hza := digit_nonnegative p u i hp
  unfold mark
  omega

/-- In a window with small positive polynomial increments, its eligible
marks have no positive difference of size at most the old diameter W. -/
theorem window_pair {p c W w u lo hi i j : Int} (hp : 0<p) (hc : 0≤c)
    (hW : W<c) (hwc : w≤c) (hwp : w≤2*p)
    (hlo : 0≤lo) (hcap : 8*hi+5<2*p-(w-1))
    (hi₀ : lo≤i) (hij : i<j) (hj₁ : j≤hi)
    (ha : low p u i<w) (hb : low p u j<w) :
    W<mark c p u j-mark c p u i ∧
    mark c p u j-mark c p u i≤c*(hi-lo)+w-1 := by
  refine ⟨?_,span_bound hp hc hi₀ hj₁ hb⟩
  by_cases hadj : j=i+1
  · subst j
    have hz := adjacent_exact hp hwp (by omega) (by omega) ha hb
    unfold mark
    rw [Int.mul_add, Int.mul_one]
    omega
  · have hmul := Int.mul_le_mul_of_nonneg_left (show i+2≤j by omega) hc
    rw [Int.mul_add] at hmul
    have hzb := digit_nonnegative p u j hp
    unfold mark
    omega

/-- All physical windows used at scales 76 through 98 are inside this
rank interval. Any eligible pair obeys the finite certificate's gap and span bounds. -/
theorem scale76to98 {u lo hi i j : Int} (hlo : 6274606≤lo)
    (hhi : hi<833894346545) (hi₀ : lo≤i) (hij : i<j) (hj₁ : j≤hi)
    (ha : low 775000000000019 u i<376000000000000)
    (hb : low 775000000000019 u j<376000000000000) :
    322000000000000 <
      mark 376000000000000 775000000000019 u j-mark 376000000000000 775000000000019 u i ∧
      mark 376000000000000 775000000000019 u j-mark 376000000000000 775000000000019 u i ≤
        376000000000000*(hi-lo)+376000000000000-1 := by
  apply window_pair (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) hi₀ hij hj₁ ha hb

end Erdos39.TwoLiftSmallWindow
