prelude
import FleetHelpers.SquareCell

namespace FleetHelpers.SquarePolar
set_option maxHeartbeats 6000000

theorem cover
    (case00 : ∀ t a b c d : Int, 0 ≤ ((2)*a) → 0 ≤ ((2)*b) → 0 ≤ ((2)*c) → 0 ≤ ((2)*d) → 0 ≤ ((2)*t+(-2)*a+(-2)*b+(-2)*c+(-2)*d) → 0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩)
    (case01 : ∀ t a b c d : Int, 0 ≤ ((2)*a) → 0 ≤ ((2)*b) → 0 ≤ ((-2)*t+(2)*c+(2)*d) → 0 ≤ ((2)*t+(-2)*d) → 0 ≤ ((2)*t+(-2)*a+(-2)*b+(-2)*c) → 0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩)
    (case02 : ∀ t a b c d : Int, 0 ≤ ((2)*a) → 0 ≤ ((-t)+b+c) → 0 ≤ (t+(-a)+(-c)) → 0 ≤ ((-t)+c+d) → 0 ≤ ((2)*t+(-a)+(-b)+(-c)+(-d)) → 0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩)
    (case03 : ∀ t a b c d : Int, 0 ≤ ((-t)+a+c) → 0 ≤ ((-t)+b+c) → 0 ≤ ((2)*t+(-2)*c) → 0 ≤ ((-t)+c+d) → 0 ≤ ((2)*t+(-a)+(-b)+(-c)+(-d)) → 0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩)
    (case04 : ∀ t a b c d : Int, 0 ≤ ((2)*a) → 0 ≤ ((-t)+b+c) → 0 ≤ ((-a)+d) → 0 ≤ (t+(-c)+(-d)) → 0 ≤ (t+(-a)+(-b)) → 0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩)
    (case05 : ∀ t a b c d : Int, 0 ≤ (a+(-d)) → 0 ≤ ((-t)+b+c) → 0 ≤ ((2)*d) → 0 ≤ (t+(-c)+(-d)) → 0 ≤ (t+(-a)+(-b)) → 0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩)
    (case06 : ∀ t a b c d : Int, 0 ≤ ((2)*a) → 0 ≤ ((-2)*t+(2)*b+(2)*c+(2)*d) → 0 ≤ ((2)*t+(-2)*c+(-2)*d) → 0 ≤ ((2)*c) → 0 ≤ ((2)*t+(-2)*a+(-2)*b+(-2)*c) → 0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩)
    (case07 : ∀ t a b c d : Int, 0 ≤ ((2)*a) → 0 ≤ ((-4)*t+(2)*b+(2)*c+(2)*d) → 0 ≤ ((2)*t+(-2)*d) → 0 ≤ ((2)*t+(-2)*c) → 0 ≤ ((2)*t+(-2)*a+(-2)*b) → 0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩)
    (case08 : ∀ t a b c d : Int, 0 ≤ ((-t)+a+b) → 0 ≤ ((2)*t+(-2)*b) → 0 ≤ ((-t)+b+c) → 0 ≤ ((-t)+b+d) → 0 ≤ ((2)*t+(-a)+(-b)+(-c)+(-d)) → 0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩)
    (case09 : ∀ t a b c d : Int, 0 ≤ ((-t)+a+b) → 0 ≤ (t+(-b)+(-d)) → 0 ≤ ((-t)+b+c) → 0 ≤ ((2)*d) → 0 ≤ ((2)*t+(-a)+(-b)+(-c)+(-d)) → 0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩)
    (case10 : ∀ t a b c d : Int, 0 ≤ ((-2)*t+(2)*a+(2)*b) → 0 ≤ ((2)*t+(-2)*b) → 0 ≤ ((-4)*t+(2)*b+(2)*c+(2)*d) → 0 ≤ ((2)*t+(-2)*d) → 0 ≤ ((4)*t+(-2)*a+(-2)*b+(-2)*c) → 0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩)
    (case11 : ∀ t a b c d : Int, 0 ≤ ((-t)+a+b) → 0 ≤ ((2)*c) → 0 ≤ (t+(-b)+(-c)) → 0 ≤ ((-t)+b+d) → 0 ≤ ((2)*t+(-a)+(-b)+(-c)+(-d)) → 0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩)
    (case12 : ∀ t a b c d : Int, 0 ≤ ((-t)+a+b) → 0 ≤ (t+(-b)+(-d)) → 0 ≤ (t+(-b)+(-c)) → 0 ≤ ((-2)*t+(2)*b+(2)*c+(2)*d) → 0 ≤ ((2)*t+(-a)+(-b)+(-c)+(-d)) → 0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩)
    (case13 : ∀ t a b c d : Int, 0 ≤ ((-2)*t+(2)*a+(2)*b) → 0 ≤ ((2)*c) → 0 ≤ ((2)*d) → 0 ≤ ((2)*t+(-2)*b+(-2)*c+(-2)*d) → 0 ≤ ((2)*t+(-2)*a) → 0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩)
    (case14 : ∀ t a b c d : Int, 0 ≤ ((-t)+a+b) → 0 ≤ ((-t)+c+d) → 0 ≤ ((4)*t+(-2)*b+(-2)*c+(-2)*d) → 0 ≤ ((-t)+b+c) → 0 ≤ ((-a)+d) → 0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩)
    (case15 : ∀ t a b c d : Int, 0 ≤ ((-t)+a+b) → 0 ≤ ((-t)+c+d) → 0 ≤ (a+(-d)) → 0 ≤ ((-t)+b+c) → 0 ≤ ((4)*t+(-2)*a+(-2)*b+(-2)*c) → 0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩)
    (case16 : ∀ t a b c d : Int, 0 ≤ ((-t)+a+b) → 0 ≤ ((-t)+c+d) → 0 ≤ ((2)*t+(-2)*d) → 0 ≤ (t+(-b)+(-c)) → 0 ≤ ((-a)+d) → 0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩)
    (case17 : ∀ t a b c d : Int, 0 ≤ ((-t)+a+b) → 0 ≤ ((-t)+c+d) → 0 ≤ (a+(-d)) → 0 ≤ (t+(-b)+(-c)) → 0 ≤ ((2)*t+(-2)*a) → 0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩)
    (case18 : ∀ t a b c d : Int, 0 ≤ ((-2)*t+(2)*a+(2)*b+(2)*c) → 0 ≤ (t+(-b)+(-c)) → 0 ≤ (t+(-a)+(-c)) → 0 ≤ ((-t)+c+d) → 0 ≤ ((2)*t+(-a)+(-b)+(-c)+(-d)) → 0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩)
    (case19 : ∀ t a b c d : Int, 0 ≤ ((-t)+a+c) → 0 ≤ (t+(-b)+(-c)) → 0 ≤ ((2)*b) → 0 ≤ ((-t)+c+d) → 0 ≤ ((2)*t+(-a)+(-b)+(-c)+(-d)) → 0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩)
    (case20 : ∀ t a b c d : Int, 0 ≤ ((-2)*t+(2)*a+(2)*b+(2)*c) → 0 ≤ (t+(-b)+(-c)) → 0 ≤ ((-a)+d) → 0 ≤ (t+(-c)+(-d)) → 0 ≤ (t+(-a)+(-b)) → 0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩)
    (case21 : ∀ t a b c d : Int, 0 ≤ (a+(-d)) → 0 ≤ (t+(-b)+(-c)) → 0 ≤ ((-2)*t+(2)*b+(2)*c+(2)*d) → 0 ≤ (t+(-c)+(-d)) → 0 ≤ (t+(-a)+(-b)) → 0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩)
    (case22 : ∀ t a b c d : Int, 0 ≤ ((-4)*t+(2)*a+(2)*b+(2)*c) → 0 ≤ ((2)*t+(-2)*c) → 0 ≤ ((2)*t+(-2)*b) → 0 ≤ ((-4)*t+(2)*b+(2)*c+(2)*d) → 0 ≤ ((6)*t+(-2)*a+(-2)*b+(-2)*c+(-2)*d) → 0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩)
    (case23 : ∀ t a b c d : Int, 0 ≤ ((-4)*t+(2)*a+(2)*b+(2)*c) → 0 ≤ ((2)*t+(-2)*c) → 0 ≤ ((-2)*t+(2)*c+(2)*d) → 0 ≤ ((4)*t+(-2)*b+(-2)*c+(-2)*d) → 0 ≤ ((2)*t+(-2)*a) → 0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩)
    (case24 : ∀ t a b c d : Int, 0 ≤ ((-2)*t+(2)*a+(2)*b+(2)*c) → 0 ≤ ((2)*d) → 0 ≤ ((2)*t+(-2)*b+(-2)*c+(-2)*d) → 0 ≤ ((2)*b) → 0 ≤ ((2)*t+(-2)*a+(-2)*b) → 0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩)
    (case25 : ∀ t a b c d : Int, 0 ≤ ((-4)*t+(2)*a+(2)*b+(2)*c) → 0 ≤ ((2)*d) → 0 ≤ ((2)*t+(-2)*c+(-2)*d) → 0 ≤ ((2)*t+(-2)*b) → 0 ≤ ((2)*t+(-2)*a) → 0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩)
    (case26 : ∀ t a b c d : Int, 0 ≤ ((-2)*t+(2)*a+(2)*b+(2)*c+(2)*d) → 0 ≤ ((2)*t+(-2)*b+(-2)*c+(-2)*d) → 0 ≤ ((2)*b) → 0 ≤ ((2)*c) → 0 ≤ ((2)*t+(-2)*a+(-2)*b+(-2)*c) → 0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩)
    (case27 : ∀ t a b c d : Int, 0 ≤ ((-2)*t+a+b+c+d) → 0 ≤ ((4)*t+(-2)*b+(-2)*c+(-2)*d) → 0 ≤ ((-t)+b+c) → 0 ≤ ((-t)+b+d) → 0 ≤ (t+(-a)+(-b)) → 0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩)
    (case28 : ∀ t a b c d : Int, 0 ≤ ((-2)*t+a+b+c+d) → 0 ≤ (t+(-b)+(-d)) → 0 ≤ ((-t)+b+c) → 0 ≤ ((2)*t+(-2)*c) → 0 ≤ (t+(-a)+(-b)) → 0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩)
    (case29 : ∀ t a b c d : Int, 0 ≤ ((-2)*t+a+b+c+d) → 0 ≤ (t+(-c)+(-d)) → 0 ≤ ((2)*t+(-2)*b) → 0 ≤ ((-t)+b+c) → 0 ≤ (t+(-a)+(-c)) → 0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩)
    (case30 : ∀ t a b c d : Int, 0 ≤ ((-2)*t+a+b+c+d) → 0 ≤ (t+(-c)+(-d)) → 0 ≤ ((-t)+a+c) → 0 ≤ ((-t)+b+c) → 0 ≤ ((4)*t+(-2)*a+(-2)*b+(-2)*c) → 0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩)
    (case31 : ∀ t a b c d : Int, 0 ≤ ((-2)*t+a+b+c+d) → 0 ≤ (t+(-c)+(-d)) → 0 ≤ ((2)*c) → 0 ≤ (t+(-b)+(-c)) → 0 ≤ (t+(-a)+(-c)) → 0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩)
    (case32 : ∀ t a b c d : Int, 0 ≤ ((-2)*t+a+b+c+d) → 0 ≤ (t+(-c)+(-d)) → 0 ≤ ((-t)+a+c) → 0 ≤ (t+(-b)+(-c)) → 0 ≤ ((2)*t+(-2)*a) → 0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩)
    (case33 : ∀ t a b c d : Int, 0 ≤ ((-2)*t+a+b+c+d) → 0 ≤ ((2)*t+(-2)*d) → 0 ≤ (t+(-b)+(-c)) → 0 ≤ ((-t)+b+d) → 0 ≤ (t+(-a)+(-b)) → 0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩)
    (case34 : ∀ t a b c d : Int, 0 ≤ ((-2)*t+a+b+c+d) → 0 ≤ (t+(-b)+(-d)) → 0 ≤ (t+(-b)+(-c)) → 0 ≤ ((2)*b) → 0 ≤ (t+(-a)+(-b)) → 0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩)
    (case35 : ∀ t a b c d : Int, 0 ≤ ((-6)*t+(2)*a+(2)*b+(2)*c+(2)*d) → 0 ≤ ((2)*t+(-2)*d) → 0 ≤ ((2)*t+(-2)*c) → 0 ≤ ((2)*t+(-2)*b) → 0 ≤ ((2)*t+(-2)*a) → 0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩)
    (t a b c d : Int) (ta : 0≤a) (tb : 0≤b) (tc : 0≤c) (td : 0≤d) (ua : a≤t) (ub : b≤t) (uc : c≤t) (ud : d≤t) :
    0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩ := by
  by_cases h1 : (t+(-a)+(-b)) ≤ 0
  · by_cases h2 : (t+(-c)+(-d)) ≤ 0
    · by_cases h3 : ((2)*t+(-a)+(-b)+(-c)) ≤ 0
      · by_cases h4 : ((2)*t+(-b)+(-c)+(-d)) ≤ 0
        · by_cases h5 : ((3)*t+(-a)+(-b)+(-c)+(-d)) ≤ 0
          · apply case35 <;> omega
          · apply case22 <;> omega
        · apply case23 <;> omega
      · by_cases h4 : (t+(-b)+(-c)) ≤ 0
        · by_cases h5 : ((2)*t+(-b)+(-c)+(-d)) ≤ 0
          · apply case10 <;> omega
          · by_cases h6 : (a+(-d)) ≤ 0
            · apply case14 <;> omega
            · apply case15 <;> omega
        · by_cases h5 : (a+(-d)) ≤ 0
          · apply case16 <;> omega
          · apply case17 <;> omega
    · by_cases h3 : (t+(-b)+(-c)) ≤ 0
      · by_cases h4 : ((2)*t+(-a)+(-b)+(-c)+(-d)) ≤ 0
        · by_cases h5 : ((2)*t+(-a)+(-b)+(-c)) ≤ 0
          · apply case25 <;> omega
          · by_cases h6 : (t+(-a)+(-c)) ≤ 0
            · apply case30 <;> omega
            · apply case29 <;> omega
        · by_cases h5 : (t+(-b)+(-d)) ≤ 0
          · apply case08 <;> omega
          · apply case09 <;> omega
      · by_cases h4 : (t+(-b)+(-c)+(-d)) ≤ 0
        · by_cases h5 : ((2)*t+(-a)+(-b)+(-c)+(-d)) ≤ 0
          · by_cases h6 : (t+(-a)+(-c)) ≤ 0
            · apply case32 <;> omega
            · apply case31 <;> omega
          · by_cases h6 : (t+(-b)+(-d)) ≤ 0
            · apply case11 <;> omega
            · apply case12 <;> omega
        · apply case13 <;> omega
  · by_cases h2 : (t+(-c)+(-d)) ≤ 0
    · by_cases h3 : (t+(-b)+(-c)) ≤ 0
      · by_cases h4 : ((2)*t+(-a)+(-b)+(-c)+(-d)) ≤ 0
        · by_cases h5 : ((2)*t+(-b)+(-c)+(-d)) ≤ 0
          · apply case07 <;> omega
          · by_cases h6 : (t+(-b)+(-d)) ≤ 0
            · apply case27 <;> omega
            · apply case28 <;> omega
        · by_cases h5 : (t+(-a)+(-c)) ≤ 0
          · apply case03 <;> omega
          · apply case02 <;> omega
      · by_cases h4 : (t+(-a)+(-b)+(-c)) ≤ 0
        · by_cases h5 : ((2)*t+(-a)+(-b)+(-c)+(-d)) ≤ 0
          · by_cases h6 : (t+(-b)+(-d)) ≤ 0
            · apply case33 <;> omega
            · apply case34 <;> omega
          · by_cases h6 : (t+(-a)+(-c)) ≤ 0
            · apply case19 <;> omega
            · apply case18 <;> omega
        · apply case01 <;> omega
    · by_cases h3 : (t+(-a)+(-b)+(-c)) ≤ 0
      · by_cases h4 : (t+(-b)+(-c)+(-d)) ≤ 0
        · by_cases h5 : (t+(-b)+(-c)) ≤ 0
          · by_cases h6 : (a+(-d)) ≤ 0
            · apply case04 <;> omega
            · apply case05 <;> omega
          · by_cases h6 : (a+(-d)) ≤ 0
            · apply case20 <;> omega
            · apply case21 <;> omega
        · apply case24 <;> omega
      · by_cases h4 : (t+(-a)+(-b)+(-c)+(-d)) ≤ 0
        · by_cases h5 : (t+(-b)+(-c)+(-d)) ≤ 0
          · apply case06 <;> omega
          · apply case26 <;> omega
        · apply case00 <;> omega

#print axioms cover
end FleetHelpers.SquarePolar
