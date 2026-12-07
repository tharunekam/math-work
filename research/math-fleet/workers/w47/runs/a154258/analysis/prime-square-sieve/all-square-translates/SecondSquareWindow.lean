module
prelude
public import FiniteSunUpper
public section
namespace SunA154258.FiniteUpper.Case1755161
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

private def factors : Array Nat := #[
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 109, 0, 0, 3, 0, 0,
    0, 0, 743, 0, 3, 109, 0, 5, 3, 0, 13, 1557623, 0, 5, 5, 0, 3, 5,
    0, 0, 0, 61, 0, 0, 5333, 0, 0, 3571, 0, 0, 1089503, 0, 0, 31, 0, 0,
    0, 0, 0, 7, 0, 0, 211, 0, 0, 5, 0, 0, 3, 0, 0, 19, 0, 0,
    0, 0, 7, 0, 3, 23, 0, 7, 3, 0, 7, 11, 0, 61, 7, 0, 3, 7,
    0, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 31, 0, 0, 3, 0, 0,
    0, 0, 0, 17, 0, 0, 19, 0, 0, 43, 0, 0, 7, 0, 0, 5, 0, 0,
    0, 0, 3, 0, 985339, 3, 0, 3, 31, 0, 3, 3, 0, 3, 3, 0, 65203, 3,
    0, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 5, 0, 0, 3, 0, 0,
    0, 0, 0, 7, 0, 0, 103, 0, 0, 75307, 0, 0, 3, 0, 0, 17, 0, 0,
    0, 0, 43, 0, 103, 1097, 0, 19, 23, 0, 1523, 19, 0, 313, 23567, 0, 23, 41,
    0, 0, 0, 19, 0, 0, 13, 0, 0, 13, 0, 0, 3, 0, 0, 19, 0, 0,
    0, 0, 0, 5, 0, 0, 5, 0, 0, 601, 0, 0, 3, 0, 0, 37, 0, 0,
    0, 0, 3, 0, 79, 3, 0, 3, 5, 0, 3, 3, 0, 3, 3, 0, 127, 3,
    0, 0, 0, 5, 0, 0, 5, 0, 0, 11, 0, 0, 7, 0, 0, 2557, 0, 0,
    0, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 43, 0, 0, 3, 0, 0,
    0, 0, 3, 0, 19, 3, 0, 3, 819977, 0, 3, 3, 0, 3, 3, 0, 13, 3,
    0, 0, 0, 1069, 0, 0, 71, 0, 0, 34513, 0, 0, 3, 0, 0, 5, 0, 0,
    0, 0, 0, 37, 0, 0, 11, 0, 0, 5, 0, 0, 5, 0, 0, 41, 0, 0,
    0, 0, 131, 0, 3, 5, 0, 719, 3, 0, 5, 7, 0, 7, 23, 0, 3, 53197,
    0, 0, 0, 3343, 0, 0, 7, 0, 0, 7, 0, 0, 3, 0, 0, 5, 0, 0,
    0, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 17, 0, 0, 3, 0, 0,
    0, 0, 13, 0, 7, 49801, 0, 17, 17, 0, 17, 17, 0, 13, 61, 0, 13, 19,
    0, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 5, 0, 0, 3, 0, 0,
    0, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 11, 0, 0, 3, 0, 0,
    0, 0, 3929, 0, 3, 7, 0, 17449, 3, 0, 23, 7, 0, 7, 23, 0, 3, 31,
    0, 0, 0, 83, 0, 0, 1755161, 0, 0, 5179, 0, 0, 23, 0, 0, 5, 0, 0,
    0, 0, 0, 3821, 0, 0, 3851, 0, 0, 31, 0, 0, 3, 0, 0, 3823, 0, 0,
    0, 0, 5, 0, 3, 60343, 0, 17, 3, 0, 17, 5, 0, 3823, 11, 0, 3, 60133,
    0, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 107, 0, 0, 3, 0, 0,
    0, 0, 0, 359, 0, 0, 37, 0, 0, 31, 0, 0, 7, 0, 0, 109, 0, 0,
    0, 0, 3, 0, 61, 3, 0, 3, 103, 0, 3, 3, 0, 3, 3, 0, 0, 0]

private theorem row0 : ∀ j : Fin 18, check 3080590453796 3080585955049 18 factors 0 j.val = true := by decide +kernel
private theorem row1 : ∀ j : Fin 18, check 3080590453796 3080585955049 18 factors 1 j.val = true := by decide +kernel
private theorem row2 : ∀ j : Fin 18, check 3080590453796 3080585955049 18 factors 2 j.val = true := by decide +kernel
private theorem row3 : ∀ j : Fin 18, check 3080590453796 3080585955049 18 factors 3 j.val = true := by decide +kernel
private theorem row4 : ∀ j : Fin 18, check 3080590453796 3080585955049 18 factors 4 j.val = true := by decide +kernel
private theorem row5 : ∀ j : Fin 18, check 3080590453796 3080585955049 18 factors 5 j.val = true := by decide +kernel
private theorem row6 : ∀ j : Fin 18, check 3080590453796 3080585955049 18 factors 6 j.val = true := by decide +kernel
private theorem row7 : ∀ j : Fin 18, check 3080590453796 3080585955049 18 factors 7 j.val = true := by decide +kernel
private theorem row8 : ∀ j : Fin 18, check 3080590453796 3080585955049 18 factors 8 j.val = true := by decide +kernel
private theorem row9 : ∀ j : Fin 18, check 3080590453796 3080585955049 18 factors 9 j.val = true := by decide +kernel
private theorem row10 : ∀ j : Fin 18, check 3080590453796 3080585955049 18 factors 10 j.val = true := by decide +kernel
private theorem row11 : ∀ j : Fin 18, check 3080590453796 3080585955049 18 factors 11 j.val = true := by decide +kernel
private theorem row12 : ∀ j : Fin 18, check 3080590453796 3080585955049 18 factors 12 j.val = true := by decide +kernel
private theorem row13 : ∀ j : Fin 18, check 3080590453796 3080585955049 18 factors 13 j.val = true := by decide +kernel
private theorem row14 : ∀ j : Fin 18, check 3080590453796 3080585955049 18 factors 14 j.val = true := by decide +kernel
private theorem row15 : ∀ j : Fin 18, check 3080590453796 3080585955049 18 factors 15 j.val = true := by decide +kernel
private theorem row16 : ∀ j : Fin 18, check 3080590453796 3080585955049 18 factors 16 j.val = true := by decide +kernel
private theorem row17 : ∀ j : Fin 18, check 3080590453796 3080585955049 18 factors 17 j.val = true := by decide +kernel
private theorem row18 : ∀ j : Fin 18, check 3080590453796 3080585955049 18 factors 18 j.val = true := by decide +kernel
private theorem row19 : ∀ j : Fin 18, check 3080590453796 3080585955049 18 factors 19 j.val = true := by decide +kernel
private theorem row20 : ∀ j : Fin 18, check 3080590453796 3080585955049 18 factors 20 j.val = true := by decide +kernel
private theorem row21 : ∀ j : Fin 18, check 3080590453796 3080585955049 18 factors 21 j.val = true := by decide +kernel
private theorem row22 : ∀ j : Fin 18, check 3080590453796 3080585955049 18 factors 22 j.val = true := by decide +kernel
private theorem row23 : ∀ j : Fin 18, check 3080590453796 3080585955049 18 factors 23 j.val = true := by decide +kernel
private theorem row24 : ∀ j : Fin 18, check 3080590453796 3080585955049 18 factors 24 j.val = true := by decide +kernel
private theorem row25 : ∀ j : Fin 18, check 3080590453796 3080585955049 18 factors 25 j.val = true := by decide +kernel
private theorem row26 : ∀ j : Fin 18, check 3080590453796 3080585955049 18 factors 26 j.val = true := by decide +kernel
private theorem row27 : ∀ j : Fin 18, check 3080590453796 3080585955049 18 factors 27 j.val = true := by decide +kernel
private theorem row28 : ∀ j : Fin 18, check 3080590453796 3080585955049 18 factors 28 j.val = true := by decide +kernel
private theorem row29 : ∀ j : Fin 18, check 3080590453796 3080585955049 18 factors 29 j.val = true := by decide +kernel
private theorem row30 : ∀ j : Fin 18, check 3080590453796 3080585955049 18 factors 30 j.val = true := by decide +kernel
private theorem row31 : ∀ j : Fin 18, check 3080590453796 3080585955049 18 factors 31 j.val = true := by decide +kernel
private theorem row32 : ∀ j : Fin 18, check 3080590453796 3080585955049 18 factors 32 j.val = true := by decide +kernel
private theorem row33 : ∀ j : Fin 18, check 3080590453796 3080585955049 18 factors 33 j.val = true := by decide +kernel

private theorem verified : ∀ i : Fin 34, ∀ j : Fin 18,
    check 3080590453796 3080585955049 18 factors i.val j.val = true := by
  intro i j
  have top := i.isLt
  by_cases cut17 : i.val < 17
  ·
    by_cases cut8 : i.val < 8
    ·
      by_cases cut4 : i.val < 4
      ·
        by_cases cut2 : i.val < 2
        ·
          by_cases cut1 : i.val < 1
          ·
            have ix : i.val = 0 := by omega
            rw [ix]
            exact row0 j
          ·
            have ix : i.val = 1 := by omega
            rw [ix]
            exact row1 j
        ·
          by_cases cut3 : i.val < 3
          ·
            have ix : i.val = 2 := by omega
            rw [ix]
            exact row2 j
          ·
            have ix : i.val = 3 := by omega
            rw [ix]
            exact row3 j
      ·
        by_cases cut6 : i.val < 6
        ·
          by_cases cut5 : i.val < 5
          ·
            have ix : i.val = 4 := by omega
            rw [ix]
            exact row4 j
          ·
            have ix : i.val = 5 := by omega
            rw [ix]
            exact row5 j
        ·
          by_cases cut7 : i.val < 7
          ·
            have ix : i.val = 6 := by omega
            rw [ix]
            exact row6 j
          ·
            have ix : i.val = 7 := by omega
            rw [ix]
            exact row7 j
    ·
      by_cases cut12 : i.val < 12
      ·
        by_cases cut10 : i.val < 10
        ·
          by_cases cut9 : i.val < 9
          ·
            have ix : i.val = 8 := by omega
            rw [ix]
            exact row8 j
          ·
            have ix : i.val = 9 := by omega
            rw [ix]
            exact row9 j
        ·
          by_cases cut11 : i.val < 11
          ·
            have ix : i.val = 10 := by omega
            rw [ix]
            exact row10 j
          ·
            have ix : i.val = 11 := by omega
            rw [ix]
            exact row11 j
      ·
        by_cases cut14 : i.val < 14
        ·
          by_cases cut13 : i.val < 13
          ·
            have ix : i.val = 12 := by omega
            rw [ix]
            exact row12 j
          ·
            have ix : i.val = 13 := by omega
            rw [ix]
            exact row13 j
        ·
          by_cases cut15 : i.val < 15
          ·
            have ix : i.val = 14 := by omega
            rw [ix]
            exact row14 j
          ·
            by_cases cut16 : i.val < 16
            ·
              have ix : i.val = 15 := by omega
              rw [ix]
              exact row15 j
            ·
              have ix : i.val = 16 := by omega
              rw [ix]
              exact row16 j
  ·
    by_cases cut25 : i.val < 25
    ·
      by_cases cut21 : i.val < 21
      ·
        by_cases cut19 : i.val < 19
        ·
          by_cases cut18 : i.val < 18
          ·
            have ix : i.val = 17 := by omega
            rw [ix]
            exact row17 j
          ·
            have ix : i.val = 18 := by omega
            rw [ix]
            exact row18 j
        ·
          by_cases cut20 : i.val < 20
          ·
            have ix : i.val = 19 := by omega
            rw [ix]
            exact row19 j
          ·
            have ix : i.val = 20 := by omega
            rw [ix]
            exact row20 j
      ·
        by_cases cut23 : i.val < 23
        ·
          by_cases cut22 : i.val < 22
          ·
            have ix : i.val = 21 := by omega
            rw [ix]
            exact row21 j
          ·
            have ix : i.val = 22 := by omega
            rw [ix]
            exact row22 j
        ·
          by_cases cut24 : i.val < 24
          ·
            have ix : i.val = 23 := by omega
            rw [ix]
            exact row23 j
          ·
            have ix : i.val = 24 := by omega
            rw [ix]
            exact row24 j
    ·
      by_cases cut29 : i.val < 29
      ·
        by_cases cut27 : i.val < 27
        ·
          by_cases cut26 : i.val < 26
          ·
            have ix : i.val = 25 := by omega
            rw [ix]
            exact row25 j
          ·
            have ix : i.val = 26 := by omega
            rw [ix]
            exact row26 j
        ·
          by_cases cut28 : i.val < 28
          ·
            have ix : i.val = 27 := by omega
            rw [ix]
            exact row27 j
          ·
            have ix : i.val = 28 := by omega
            rw [ix]
            exact row28 j
      ·
        by_cases cut31 : i.val < 31
        ·
          by_cases cut30 : i.val < 30
          ·
            have ix : i.val = 29 := by omega
            rw [ix]
            exact row29 j
          ·
            have ix : i.val = 30 := by omega
            rw [ix]
            exact row30 j
        ·
          by_cases cut32 : i.val < 32
          ·
            have ix : i.val = 31 := by omega
            rw [ix]
            exact row31 j
          ·
            by_cases cut33 : i.val < 33
            ·
              have ix : i.val = 32 := by omega
              rw [ix]
              exact row32 j
            ·
              have ix : i.val = 33 := by omega
              rw [ix]
              exact row33 j

/-- Every eligible odd prime summand for this input is at least 4,180,872 below the square center. -/
theorem sharp_upper (f : Nat → Nat) (z : f 0=0) (o : f 1=1)
    (rec : ∀ k, f (k+2) = f k + f (k+1)) (p i j : Nat) (hi : 1<i) (hj : 1<j)
    (hp : p%2=1) (eligible : f i%2=1 ∨ f j%2=1) (eq : p + f i + (f j)^2 = 3080590453796)
    (prime : ∀ d, 1<d → d<p → p%d≠0) : p+4180872 ≤ 1755161^2 := by
  have ub := bound_of_table f z o rec 3080590453796 3080585955049 34 18 factors
    (by decide +kernel) (by decide +kernel) verified p i j hi hj hp eligible eq prime
  omega

#print axioms sharp_upper
end SunA154258.FiniteUpper.Case1755161
