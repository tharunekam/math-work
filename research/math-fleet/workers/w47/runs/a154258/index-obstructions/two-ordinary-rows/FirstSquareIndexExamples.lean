import FirstSquareIndex

namespace A154258.FirstSquareIndex
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem even_2_rows_1 : Occurs [2,3] 0 3 := by
  apply certify (M := 202) (r := 99) (h := 5) (s := 2) <;> decide +kernel
#print axioms even_2_rows_1

theorem even_2_rows_2 : Occurs [2,3] 0 5 := by
  apply certify (M := 606) (r := 77) (h := 27) (s := 3) <;> decide +kernel
#print axioms even_2_rows_2

theorem even_2_rows_3 : Occurs [2,3] 0 13 := by
  apply certify (M := 1974) (r := 1901) (h := 54291) (s := 3) <;> decide +kernel
#print axioms even_2_rows_3

theorem even_2_rows_4 : Occurs [2,3] 0 35 := by
  apply certify (M := 3990) (r := 2741) (h := 85146110326227) (s := 3) <;> decide +kernel
#print axioms even_2_rows_4

theorem even_2_rows_5 : Occurs [2,3] 0 48 := by
  apply certify (M := 2797158) (r := 1828843) (h := 23112315624967704577) (s := 2) <;> decide +kernel
#print axioms even_2_rows_5

theorem odd_2_rows_1 : Occurs [2,4] 1 2 := by
  apply certify (M := 2) (r := 1) (h := 2) (s := 2) <;> decide +kernel
#print axioms odd_2_rows_1

theorem odd_2_rows_2 : Occurs [2,4] 1 5 := by
  apply certify (M := 30) (r := 11) (h := 26) (s := 2) <;> decide +kernel
#print axioms odd_2_rows_2

theorem odd_2_rows_3 : Occurs [2,4] 1 7 := by
  apply certify (M := 3030) (r := 2987) (h := 170) (s := 2) <;> decide +kernel
#print axioms odd_2_rows_3

theorem odd_2_rows_4 : Occurs [2,4] 1 20 := by
  apply certify (M := 3990) (r := 1789) (h := 45765228) (s := 4) <;> decide +kernel
#print axioms odd_2_rows_4

theorem odd_2_rows_5 : Occurs [2,4] 1 37 := by
  apply certify (M := 30030) (r := 17357) (h := 583600122205490) (s := 2) <;> decide +kernel
#print axioms odd_2_rows_5

theorem odd_2_rows_6 : Occurs [2,4] 1 53 := by
  apply certify (M := 979133825670) (r := 704493632567) (h := 2842626904444117715930) (s := 2) <;> decide +kernel
#print axioms odd_2_rows_6

theorem even_3_rows_6 : Occurs [2,3,4] 0 30 := by
  apply certify (M := 34397790) (r := 28585129) (h := 692290561603) (s := 4) <;> decide +kernel
#print axioms even_3_rows_6

theorem even_3_rows_7 : Occurs [2,3,4] 0 56 := by
  apply certify (M := 132878130) (r := 115624819) (h := 51008870112024444436091) (s := 3) <;> decide +kernel
#print axioms even_3_rows_7

theorem odd_3_rows_7 : Occurs [2,4,5] 1 20 := by
  apply certify (M := 356084577030) (r := 125368287599) (h := 45765230) (s := 5) <;> decide +kernel
#print axioms odd_3_rows_7

theorem odd_3_rows_8 : Occurs [2,4,5] 1 37 := by
  apply certify (M := 17310726510) (r := 8892901469) (h := 583600122205490) (s := 2) <;> decide +kernel
#print axioms odd_3_rows_8

theorem odd_3_rows_9 : Occurs [2,4,5] 1 55 := by
  apply certify (M := 7831473997671865470930) (r := 5483028149769796576949) (h := 19483654655064681378028) (s := 4) <;> decide +kernel
#print axioms odd_3_rows_9

theorem odd_3_rows_10 : Occurs [2,4,5] 1 80 := by
  apply certify (M := 429899960490) (r := 74922257831) (h := 548343166545930114299087489259228) (s := 4) <;> decide +kernel
#print axioms odd_3_rows_10

end A154258.FirstSquareIndex
