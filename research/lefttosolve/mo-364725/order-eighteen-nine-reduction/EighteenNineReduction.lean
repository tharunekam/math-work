import Mathlib

/-! Conditional scalar implications for coverage nine; not a proof of physical geometry. -/
namespace MO364725.Resume.EighteenNineReduction

theorem three_high_chambers_impossible (rows slots overlaps : ℕ)
    (_rows : rows ≤ 5) (_slots : 9 ≤ slots) (_overlaps : overlaps ≤ 3)
    (_union : slots ≤ rows + overlaps) : False := by omega

theorem one_high_chamber_impossible (B H slots overlaps : ℕ)
    (_cols : B + H ≤ 9) (_high : H = 1) (_slots : 12 ≤ slots)
    (_overlaps : overlaps ≤ 3) (_union : slots ≤ B + overlaps) : False := by omega

theorem four_rows_two_types_impossible (A B l types : ℕ)
    (_cols : A+B=9) (_b : 9≤B) (_l : l=1) (_types : types=2)
    (_degree : 3≤A+types) : False := by omega

theorem three_rows_two_types (A B types : ℕ)
    (_cols : A+B=9) (_b : 8≤B) (_types : types=2)
    (_degree : 3≤A+types) : A=1 ∧ B=8 := by omega

theorem five_rows_four_plus_one (A B big small : ℕ)
    (_cols : A+B=9) (_union : big+small=B)
    (_big : 6≤big) (_small : 3≤small) :
    A=0 ∧ B=9 ∧ big=6 ∧ small=3 := by omega

theorem saturated_pair_overlaps (one two three four : ℕ)
    (_union : one+two+three+four=6)
    (_inc : one+2*two+3*three+4*four=12)
    (_pairs : two+3*three+6*four≤6) :
    one=0 ∧ two=6 ∧ three=0 ∧ four=0 := by omega

end MO364725.Resume.EighteenNineReduction
