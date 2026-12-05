import FirstShiftTheorem

namespace A154258.FirstShift
set_option maxRecDepth 120000
set_option maxHeartbeats 100000000

theorem even_1 : Occurs 5 := by
  apply certify (M := 6) (r := 1) (s := 2) (t := 3) <;> decide
#print axioms even_1

theorem even_2 : Occurs 7 := by
  apply certify (M := 30) (r := 23) (s := 4) (t := 3) <;> decide
#print axioms even_2

theorem even_3 : Occurs 11 := by
  apply certify (M := 210) (r := 199) (s := 3) (t := 4) <;> decide
#print axioms even_3

theorem even_4 : Occurs 35 := by
  apply certify (M := 2310) (r := 487) (s := 9) (t := 2) <;> decide
#print axioms even_4

theorem even_5 : Occurs 93 := by
  apply certify (M := 72930) (r := 46649) (s := 11) (t := 3) <;> decide
#print axioms even_5

theorem even_6 : Occurs 169 := by
  apply certify (M := 3209430) (r := 1437649) (s := 12) (t := 5) <;> decide
#print axioms even_6

theorem even_7 : Occurs 449 := by
  apply certify (M := 213122910) (r := 55798441) (s := 6) (t := 8) <;> decide
#print axioms even_7

theorem even_8 : Occurs 779 := by
  apply certify (M := 4732938210) (r := 2579412841) (s := 15) (t := 7) <;> decide
#print axioms even_8

theorem even_9 : Occurs 1177 := by
  apply certify (M := 1098547344510) (r := 499075097461) (s := 8) (t := 9) <;> decide
#print axioms even_9

theorem odd_1 : Occurs 4 := by
  apply certify (M := 6) (r := 1) (s := 4) (t := 2) <;> decide
#print axioms odd_1

theorem odd_2 : Occurs 6 := by
  apply certify (M := 30) (r := 23) (s := 5) (t := 2) <;> decide
#print axioms odd_2

theorem odd_3 : Occurs 14 := by
  apply certify (M := 210) (r := 83) (s := 5) (t := 4) <;> decide
#print axioms odd_3

theorem odd_4 : Occurs 26 := by
  apply certify (M := 2310) (r := 1121) (s := 2) (t := 5) <;> decide
#print axioms odd_4

theorem odd_5 : Occurs 98 := by
  apply certify (M := 30030) (r := 14513) (s := 11) (t := 4) <;> decide
#print axioms odd_5

theorem odd_6 : Occurs 182 := by
  apply certify (M := 570570) (r := 194609) (s := 7) (t := 7) <;> decide
#print axioms odd_6

theorem odd_7 : Occurs 258 := by
  apply certify (M := 87089730) (r := 79741247) (s := 11) (t := 7) <;> decide
#print axioms odd_7

theorem odd_8 : Occurs 546 := by
  apply certify (M := 21781073370) (r := 10090736081) (s := 14) (t := 7) <;> decide
#print axioms odd_8

theorem odd_9 : Occurs 1428 := by
  apply certify (M := 566420544690) (r := 308096549459) (s := 16) (t := 8) <;> decide
#print axioms odd_9

theorem even_10 : Occurs 4245 := by
  apply certify (M := 2720171363910) (r := 2633252934203) (s := 19) (t := 6) <;> decide
#print axioms even_10

theorem odd_10 : Occurs 4012 := by
  apply certify (M := 59765121345930) (r := 6291863813549) (s := 16) (t := 10) <;> decide
#print axioms odd_10

theorem even_11 : Occurs 7923 := by
  apply certify (M := 2192392306914810) (r := 1918722318475337) (s := 3) (t := 11) <;> decide
#print axioms even_11

theorem odd_11 : Occurs 6934 := by
  apply certify (M := 1459739259148170) (r := 501111294546257) (s := 20) (t := 7) <;> decide
#print axioms odd_11

theorem even_12 : Occurs 20825 := by
  apply certify (M := 9113495047948830) (r := 2416623346429279) (s := 11) (t := 12) <;> decide
#print axioms even_12

theorem odd_12 : Occurs 28826 := by
  apply certify (M := 652057033497870) (r := 617133620967091) (s := 23) (t := 7) <;> decide
#print axioms odd_12

theorem even_least_12 : Occurs 20749 := by
  apply certify (M := 4216111456887330) (r := 4153359982321111) (s := 7) (t := 12) <;> decide
#print axioms even_least_12

end A154258.FirstShift
