module
prelude
public import FiniteSunUpper
public section
namespace SunA154258.FiniteUpper.Case1860757
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

private def factors : Array Nat := #[
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 7, 0, 0, 3, 0, 0, 3,
    0, 0, 7, 0, 3, 13, 0, 5, 3, 0, 7, 61, 0, 5, 5, 0, 3, 5, 0,
    0, 0, 0, 5651, 0, 0, 16937, 0, 0, 587, 0, 0, 31, 0, 0, 47, 0, 0, 31,
    0, 0, 0, 17, 0, 0, 421, 0, 0, 5, 0, 0, 3, 0, 0, 17, 0, 0, 5,
    0, 0, 17, 0, 3, 109, 0, 67, 3, 0, 647, 634279, 0, 21757, 113, 0, 3, 17, 0,
    0, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 13, 0, 0, 3, 0, 0, 3,
    0, 0, 0, 41, 0, 0, 29, 0, 0, 1643357, 0, 0, 17117, 0, 0, 5, 0, 0, 0,
    0, 0, 3, 0, 11, 3, 0, 3, 139, 0, 3, 3, 0, 3, 3, 0, 11, 3, 0,
    0, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 5, 0, 0, 3, 0, 0, 0,
    0, 0, 0, 31, 0, 0, 11, 0, 0, 29, 0, 0, 3, 0, 0, 127, 0, 0, 0,
    0, 0, 17, 0, 11, 227, 0, 13, 107, 0, 23, 71, 0, 479, 11, 0, 11, 17, 0,
    0, 0, 0, 61, 0, 0, 7, 0, 0, 7, 0, 0, 3, 0, 0, 7, 0, 0, 0,
    0, 0, 0, 5, 0, 0, 5, 0, 0, 71, 0, 0, 3, 0, 0, 13, 0, 0, 0,
    0, 0, 3, 0, 7, 3, 0, 3, 5, 0, 3, 3, 0, 3, 3, 0, 59, 3, 0,
    0, 0, 0, 5, 0, 0, 5, 0, 0, 139, 0, 0, 43, 0, 0, 1879, 0, 0, 0,
    0, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 7, 0, 0, 3, 0, 0, 0,
    0, 0, 3, 0, 7, 3, 0, 3, 271, 0, 3, 3, 0, 3, 3, 0, 43, 3, 0,
    0, 0, 0, 19, 0, 0, 7, 0, 0, 7, 0, 0, 3, 0, 0, 5, 0, 0, 0,
    0, 0, 0, 19, 0, 0, 38461, 0, 0, 5, 0, 0, 5, 0, 0, 19, 0, 0, 0,
    0, 0, 13, 0, 3, 5, 0, 317, 3, 0, 5, 419, 0, 13, 11, 0, 3, 197, 0,
    0, 0, 0, 6899, 0, 0, 11, 0, 0, 419, 0, 0, 3, 0, 0, 5, 0, 0, 0,
    0, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 293, 0, 0, 3, 0, 0, 0,
    0, 0, 29, 0, 49409, 47, 0, 229, 67, 0, 293, 13, 0, 29, 1860757, 0, 29, 13, 0,
    0, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 5, 0, 0, 3, 0, 0, 0,
    0, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 17, 0, 0, 3, 0, 0, 0,
    0, 0, 1619, 0, 3, 1231, 0, 13, 3, 0, 89, 479153, 0, 89, 13, 0, 3, 1193, 0,
    0, 0, 0, 557, 0, 0, 17, 0, 0, 109, 0, 0, 13, 0, 0, 5, 0, 0, 0,
    0, 0, 0, 4027, 0, 0, 7, 0, 0, 7, 0, 0, 3, 0, 0, 7, 0, 0, 0,
    0, 0, 5, 0, 3, 7, 0, 13, 3, 0, 1489, 5, 0, 7, 13, 0, 3, 131, 0,
    0, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 7, 0, 0, 3, 0, 0, 0,
    0, 0, 0, 47, 0, 0, 11, 0, 0, 2029, 0, 0, 563, 0, 0, 1601443, 0, 0, 0,
    0, 0, 3, 0, 7, 3, 0, 3, 43, 0, 3, 3, 0, 3, 3, 0, 27653, 3, 0,
    0, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 7, 0, 0, 3, 0, 0, 0]

private theorem row0 : ∀ j : Fin 19, check 3462416801546 3462410124469 19 factors 0 j.val = true := by decide +kernel
private theorem row1 : ∀ j : Fin 19, check 3462416801546 3462410124469 19 factors 1 j.val = true := by decide +kernel
private theorem row2 : ∀ j : Fin 19, check 3462416801546 3462410124469 19 factors 2 j.val = true := by decide +kernel
private theorem row3 : ∀ j : Fin 19, check 3462416801546 3462410124469 19 factors 3 j.val = true := by decide +kernel
private theorem row4 : ∀ j : Fin 19, check 3462416801546 3462410124469 19 factors 4 j.val = true := by decide +kernel
private theorem row5 : ∀ j : Fin 19, check 3462416801546 3462410124469 19 factors 5 j.val = true := by decide +kernel
private theorem row6 : ∀ j : Fin 19, check 3462416801546 3462410124469 19 factors 6 j.val = true := by decide +kernel
private theorem row7 : ∀ j : Fin 19, check 3462416801546 3462410124469 19 factors 7 j.val = true := by decide +kernel
private theorem row8 : ∀ j : Fin 19, check 3462416801546 3462410124469 19 factors 8 j.val = true := by decide +kernel
private theorem row9 : ∀ j : Fin 19, check 3462416801546 3462410124469 19 factors 9 j.val = true := by decide +kernel
private theorem row10 : ∀ j : Fin 19, check 3462416801546 3462410124469 19 factors 10 j.val = true := by decide +kernel
private theorem row11 : ∀ j : Fin 19, check 3462416801546 3462410124469 19 factors 11 j.val = true := by decide +kernel
private theorem row12 : ∀ j : Fin 19, check 3462416801546 3462410124469 19 factors 12 j.val = true := by decide +kernel
private theorem row13 : ∀ j : Fin 19, check 3462416801546 3462410124469 19 factors 13 j.val = true := by decide +kernel
private theorem row14 : ∀ j : Fin 19, check 3462416801546 3462410124469 19 factors 14 j.val = true := by decide +kernel
private theorem row15 : ∀ j : Fin 19, check 3462416801546 3462410124469 19 factors 15 j.val = true := by decide +kernel
private theorem row16 : ∀ j : Fin 19, check 3462416801546 3462410124469 19 factors 16 j.val = true := by decide +kernel
private theorem row17 : ∀ j : Fin 19, check 3462416801546 3462410124469 19 factors 17 j.val = true := by decide +kernel
private theorem row18 : ∀ j : Fin 19, check 3462416801546 3462410124469 19 factors 18 j.val = true := by decide +kernel
private theorem row19 : ∀ j : Fin 19, check 3462416801546 3462410124469 19 factors 19 j.val = true := by decide +kernel
private theorem row20 : ∀ j : Fin 19, check 3462416801546 3462410124469 19 factors 20 j.val = true := by decide +kernel
private theorem row21 : ∀ j : Fin 19, check 3462416801546 3462410124469 19 factors 21 j.val = true := by decide +kernel
private theorem row22 : ∀ j : Fin 19, check 3462416801546 3462410124469 19 factors 22 j.val = true := by decide +kernel
private theorem row23 : ∀ j : Fin 19, check 3462416801546 3462410124469 19 factors 23 j.val = true := by decide +kernel
private theorem row24 : ∀ j : Fin 19, check 3462416801546 3462410124469 19 factors 24 j.val = true := by decide +kernel
private theorem row25 : ∀ j : Fin 19, check 3462416801546 3462410124469 19 factors 25 j.val = true := by decide +kernel
private theorem row26 : ∀ j : Fin 19, check 3462416801546 3462410124469 19 factors 26 j.val = true := by decide +kernel
private theorem row27 : ∀ j : Fin 19, check 3462416801546 3462410124469 19 factors 27 j.val = true := by decide +kernel
private theorem row28 : ∀ j : Fin 19, check 3462416801546 3462410124469 19 factors 28 j.val = true := by decide +kernel
private theorem row29 : ∀ j : Fin 19, check 3462416801546 3462410124469 19 factors 29 j.val = true := by decide +kernel
private theorem row30 : ∀ j : Fin 19, check 3462416801546 3462410124469 19 factors 30 j.val = true := by decide +kernel
private theorem row31 : ∀ j : Fin 19, check 3462416801546 3462410124469 19 factors 31 j.val = true := by decide +kernel
private theorem row32 : ∀ j : Fin 19, check 3462416801546 3462410124469 19 factors 32 j.val = true := by decide +kernel
private theorem row33 : ∀ j : Fin 19, check 3462416801546 3462410124469 19 factors 33 j.val = true := by decide +kernel
private theorem row34 : ∀ j : Fin 19, check 3462416801546 3462410124469 19 factors 34 j.val = true := by decide +kernel

private theorem verified : ∀ i : Fin 35, ∀ j : Fin 19,
    check 3462416801546 3462410124469 19 factors i.val j.val = true := by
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
    by_cases cut26 : i.val < 26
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
            by_cases cut25 : i.val < 25
            ·
              have ix : i.val = 24 := by omega
              rw [ix]
              exact row24 j
            ·
              have ix : i.val = 25 := by omega
              rw [ix]
              exact row25 j
    ·
      by_cases cut30 : i.val < 30
      ·
        by_cases cut28 : i.val < 28
        ·
          by_cases cut27 : i.val < 27
          ·
            have ix : i.val = 26 := by omega
            rw [ix]
            exact row26 j
          ·
            have ix : i.val = 27 := by omega
            rw [ix]
            exact row27 j
        ·
          by_cases cut29 : i.val < 29
          ·
            have ix : i.val = 28 := by omega
            rw [ix]
            exact row28 j
          ·
            have ix : i.val = 29 := by omega
            rw [ix]
            exact row29 j
      ·
        by_cases cut32 : i.val < 32
        ·
          by_cases cut31 : i.val < 31
          ·
            have ix : i.val = 30 := by omega
            rw [ix]
            exact row30 j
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
            by_cases cut34 : i.val < 34
            ·
              have ix : i.val = 33 := by omega
              rw [ix]
              exact row33 j
            ·
              have ix : i.val = 34 := by omega
              rw [ix]
              exact row34 j

/-- Every eligible odd prime summand for this input is at least 6,488,580 below the square center. -/
theorem sharp_upper (f : Nat → Nat) (z : f 0=0) (o : f 1=1)
    (rec : ∀ k, f (k+2) = f k + f (k+1)) (p i j : Nat) (hi : 1<i) (hj : 1<j)
    (hp : p%2=1) (eligible : f i%2=1 ∨ f j%2=1) (eq : p + f i + (f j)^2 = 3462416801546)
    (prime : ∀ d, 1<d → d<p → p%d≠0) : p+6488580 ≤ 1860757^2 := by
  have ub := bound_of_table f z o rec 3462416801546 3462410124469 35 19 factors
    (by decide +kernel) (by decide +kernel) verified p i j hi hj hp eligible eq prime
  omega

#print axioms sharp_upper
end SunA154258.FiniteUpper.Case1860757
