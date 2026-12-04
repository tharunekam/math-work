import BoundedCount

namespace HouZengUpperN923076444540835

open HouZengCertificate OMA.S_oeis_a154404

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

private def exceptions : List (ℕ × ℕ) := [(3, 5), (42, 13), (48, 21)]

private def row2 : List ℕ := [0, 11, 2, 37, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid2 : tableRowOK 923076444540835 29 2 exceptions row2 = true := by decide

private def row3 : List ℕ := [0, 2, 3, 2, 3, 0, 11, 2, 3, 3, 3, 19, 19, 19, 19, 2, 19, 7, 11, 11, 11, 61, 240049, 23, 7, 1073651, 3, 3, 3]
private theorem valid3 : tableRowOK 923076444540835 29 3 exceptions row3 = true := by decide

private def row4 : List ℕ := [0, 3, 2, 31, 2, 2, 2, 557, 2, 2, 2, 2, 2, 2, 2, 2143, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid4 : tableRowOK 923076444540835 29 4 exceptions row4 = true := by decide

private def row5 : List ℕ := [0, 37, 2, 3, 2, 2, 2, 163, 2, 2, 2, 2, 2, 2, 2, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid5 : tableRowOK 923076444540835 29 5 exceptions row5 = true := by decide

private def row6 : List ℕ := [0, 2, 3, 2, 3, 5, 5, 2, 3, 3, 3, 6714893, 5, 1203457, 11447, 2, 31, 31, 31, 31, 31, 31, 31, 17, 31, 5, 3, 3, 3]
private theorem valid6 : tableRowOK 923076444540835 29 6 exceptions row6 = true := by decide

private def row7 : List ℕ := [0, 643, 2, 7, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid7 : tableRowOK 923076444540835 29 7 exceptions row7 = true := by decide

private def row8 : List ℕ := [0, 3, 2, 13, 2, 2, 2, 5, 2, 2, 2, 2, 2, 2, 2, 19, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid8 : tableRowOK 923076444540835 29 8 exceptions row8 = true := by decide

private def row9 : List ℕ := [0, 2, 6301, 2, 59, 3, 3, 2, 59, 17, 5, 5, 17, 17, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17]
private theorem valid9 : tableRowOK 923076444540835 29 9 exceptions row9 = true := by decide

private def row10 : List ℕ := [0, 593, 2, 5, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid10 : tableRowOK 923076444540835 29 10 exceptions row10 = true := by decide

private def row11 : List ℕ := [0, 5, 2, 3, 2, 2, 2, 827, 2, 2, 2, 2, 2, 2, 2, 7, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid11 : tableRowOK 923076444540835 29 11 exceptions row11 = true := by decide

private def row12 : List ℕ := [0, 2, 29, 2, 7, 7, 67, 2, 379, 2767, 5, 3, 3, 3, 29, 2, 67853, 15299, 7, 7, 47, 199, 19, 17, 11, 7, 7, 7, 7]
private theorem valid12 : tableRowOK 923076444540835 29 12 exceptions row12 = true := by decide

private def row13 : List ℕ := [0, 13, 2, 3, 2, 2, 2, 7, 2, 2, 2, 2, 2, 2, 2, 29, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid13 : tableRowOK 923076444540835 29 13 exceptions row13 = true := by decide

private def row14 : List ℕ := [0, 29, 2, 3, 2, 2, 2, 13, 2, 2, 2, 2, 2, 2, 2, 53, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid14 : tableRowOK 923076444540835 29 14 exceptions row14 = true := by decide

private def row15 : List ℕ := [0, 2, 17, 2, 13, 3, 3, 2, 5, 107, 7, 19, 19, 5, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 29, 29, 5]
private theorem valid15 : tableRowOK 923076444540835 29 15 exceptions row15 = true := by decide

private def row16 : List ℕ := [0, 3, 2, 11, 2, 2, 2, 53, 2, 2, 2, 2, 2, 2, 2, 29, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid16 : tableRowOK 923076444540835 29 16 exceptions row16 = true := by decide

private def row17 : List ℕ := [0, 17, 2, 499, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid17 : tableRowOK 923076444540835 29 17 exceptions row17 = true := by decide

private def row18 : List ℕ := [0, 2, 19, 2, 11, 3, 3, 2, 1019, 17, 5, 5, 17, 17, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17]
private theorem valid18 : tableRowOK 923076444540835 29 18 exceptions row18 = true := by decide

private def row19 : List ℕ := [0, 11, 2, 3, 2, 2, 2, 5, 2, 2, 2, 2, 2, 2, 2, 643, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid19 : tableRowOK 923076444540835 29 19 exceptions row19 = true := by decide

private def row20 : List ℕ := [0, 3, 2, 5, 2, 2, 2, 199, 2, 2, 2, 2, 2, 2, 2, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid20 : tableRowOK 923076444540835 29 20 exceptions row20 = true := by decide

private def row21 : List ℕ := [0, 2, 3, 2, 3, 281, 7, 2, 3, 3, 3, 13, 19, 19, 7, 2, 19, 17, 17, 41687, 13, 7, 7, 13, 5, 101, 3, 3, 3]
private theorem valid21 : tableRowOK 923076444540835 29 21 exceptions row21 = true := by decide

private def row22 : List ℕ := [0, 11, 2, 3, 2, 2, 2, 5, 2, 2, 2, 2, 2, 2, 2, 31, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid22 : tableRowOK 923076444540835 29 22 exceptions row22 = true := by decide

private def row23 : List ℕ := [0, 53, 2, 7, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid23 : tableRowOK 923076444540835 29 23 exceptions row23 = true := by decide

private def row24 : List ℕ := [0, 2, 5, 2, 16417, 5, 5, 2, 23, 5, 11, 3, 3, 3, 11, 2, 53, 197, 151, 109579, 7, 5483, 757, 877, 17, 5, 5, 11, 2017]
private theorem valid24 : tableRowOK 923076444540835 29 24 exceptions row24 = true := by decide

private def row25 : List ℕ := [0, 1471, 2, 5, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid25 : tableRowOK 923076444540835 29 25 exceptions row25 = true := by decide

private def row26 : List ℕ := [0, 13, 2, 7, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid26 : tableRowOK 923076444540835 29 26 exceptions row26 = true := by decide

private def row27 : List ℕ := [0, 2, 3, 2, 3, 5, 5, 2, 3, 3, 3, 17, 5, 17, 7, 2, 29, 11, 11, 11, 11, 7, 7, 29, 29, 5, 3, 3, 3]
private theorem valid27 : tableRowOK 923076444540835 29 27 exceptions row27 = true := by decide

private def row28 : List ℕ := [0, 3, 2, 683, 2, 2, 2, 5, 2, 2, 2, 2, 2, 2, 2, 108677, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid28 : tableRowOK 923076444540835 29 28 exceptions row28 = true := by decide

private def row29 : List ℕ := [0, 5, 2, 3, 2, 2, 2, 7, 2, 2, 2, 2, 2, 2, 2, 29, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid29 : tableRowOK 923076444540835 29 29 exceptions row29 = true := by decide

private def row30 : List ℕ := [0, 2, 3, 2, 3, 17, 31, 2, 3, 3, 3, 11, 11, 5, 5, 2, 5, 5, 5, 5, 5, 5, 5, 5, 17, 29, 3, 3, 3]
private theorem valid30 : tableRowOK 923076444540835 29 30 exceptions row30 = true := by decide

private def row31 : List ℕ := [0, 5, 2, 1451, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid31 : tableRowOK 923076444540835 29 31 exceptions row31 = true := by decide

private def row32 : List ℕ := [0, 3, 2, 19, 2, 2, 2, 103, 2, 2, 2, 2, 2, 2, 2, 1263961, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid32 : tableRowOK 923076444540835 29 32 exceptions row32 = true := by decide

private def row33 : List ℕ := [0, 2, 5, 2, 223, 3, 3, 2, 11, 5, 7, 19, 5, 19, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 59, 11]
private theorem valid33 : tableRowOK 923076444540835 29 33 exceptions row33 = true := by decide

private def row34 : List ℕ := [0, 17, 2, 13, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid34 : tableRowOK 923076444540835 29 34 exceptions row34 = true := by decide

private def row35 : List ℕ := [0, 19, 2, 3, 2, 2, 2, 7, 2, 2, 2, 2, 2, 2, 2, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid35 : tableRowOK 923076444540835 29 35 exceptions row35 = true := by decide

private def row36 : List ℕ := [0, 2, 19, 2, 32213, 37, 179, 2, 29, 17, 17, 3, 3, 3, 17, 2, 31, 31, 31, 19, 19, 31, 31, 31, 31, 31, 17, 17, 17]
private theorem valid36 : tableRowOK 923076444540835 29 36 exceptions row36 = true := by decide

private def row37 : List ℕ := [0, 19, 2, 3, 2, 2, 2, 11, 2, 2, 2, 2, 2, 2, 2, 7, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid37 : tableRowOK 923076444540835 29 37 exceptions row37 = true := by decide

private def row38 : List ℕ := [0, 5, 2, 3, 2, 2, 2, 53, 2, 2, 2, 2, 2, 2, 2, 109, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid38 : tableRowOK 923076444540835 29 38 exceptions row38 = true := by decide

private def row39 : List ℕ := [0, 2, 13, 2, 5, 3, 3, 2, 563, 353, 19, 19, 19, 13, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 7081001, 5, 29]
private theorem valid39 : tableRowOK 923076444540835 29 39 exceptions row39 = true := by decide

private def row40 : List ℕ := [0, 3, 2, 5, 2, 2, 2, 2647, 2, 2, 2, 2, 2, 2, 2, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid40 : tableRowOK 923076444540835 29 40 exceptions row40 = true := by decide

private def row41 : List ℕ := [0, 11, 2, 7, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid41 : tableRowOK 923076444540835 29 41 exceptions row41 = true := by decide

private def row42 : List ℕ := [0, 2, 139361, 2, 5, 3, 3, 2, 13, 13, 13, 13, 9743, 0, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 107, 5, 53]
private theorem valid42 : tableRowOK 923076444540835 29 42 exceptions row42 = true := by decide

private def row43 : List ℕ := [0, 13, 2, 3, 2, 2, 2, 11, 2, 2, 2, 2, 2, 2, 2, 7, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid43 : tableRowOK 923076444540835 29 43 exceptions row43 = true := by decide

private def row44 : List ℕ := [0, 3, 2, 41, 2, 2, 2, 113, 2, 2, 2, 2, 2, 2, 2, 19, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid44 : tableRowOK 923076444540835 29 44 exceptions row44 = true := by decide

private def row45 : List ℕ := [0, 2, 3, 2, 3, 6337, 13, 2, 3, 3, 3, 17, 17, 5, 5, 2, 5, 5, 5, 5, 5, 5, 5, 5, 7, 11, 3, 3, 3]
private theorem valid45 : tableRowOK 923076444540835 29 45 exceptions row45 = true := by decide

private def row46 : List ℕ := [0, 13469, 2, 3, 2, 2, 2, 8653283, 2, 2, 2, 2, 2, 2, 2, 331, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid46 : tableRowOK 923076444540835 29 46 exceptions row46 = true := by decide

private def row47 : List ℕ := [0, 463, 2, 13, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid47 : tableRowOK 923076444540835 29 47 exceptions row47 = true := by decide

private def row48 : List ℕ := [0, 2, 35527, 2, 5, 151, 701, 2, 23, 7, 83, 3, 3, 3, 809, 2, 1414397, 20117, 367, 8175379, 7, 0, 19, 17, 5, 23, 312701, 5, 4567]
private theorem valid48 : tableRowOK 923076444540835 29 48 exceptions row48 = true := by decide

private def row49 : List ℕ := [0, 5, 2, 17, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid49 : tableRowOK 923076444540835 29 49 exceptions row49 = true := by decide

private def row50 : List ℕ := [0, 31, 2, 5, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid50 : tableRowOK 923076444540835 29 50 exceptions row50 = true := by decide

private def row51 : List ℕ := [0, 2, 3, 2, 3, 41, 73, 2, 3, 3, 3, 5, 19, 19, 19, 2, 19, 7, 17, 71, 73, 32749, 149, 23, 7, 61, 3, 3, 3]
private theorem valid51 : tableRowOK 923076444540835 29 51 exceptions row51 = true := by decide

private def row52 : List ℕ := [0, 3, 2, 127, 2, 2, 2, 9769, 2, 2, 2, 2, 2, 2, 2, 31, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid52 : tableRowOK 923076444540835 29 52 exceptions row52 = true := by decide

private def row53 : List ℕ := [0, 17, 2, 3, 2, 2, 2, 11, 2, 2, 2, 2, 2, 2, 2, 7, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid53 : tableRowOK 923076444540835 29 53 exceptions row53 = true := by decide

private def row54 : List ℕ := [0, 2, 3, 2, 3, 23, 25493933, 2, 3, 3, 3, 17, 17, 17, 11, 2, 2779201, 4919, 71, 19, 19, 41, 41, 41, 41, 41, 3, 3, 3]
private theorem valid54 : tableRowOK 923076444540835 29 54 exceptions row54 = true := by decide

private def row55 : List ℕ := [0, 17, 2, 5, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid55 : tableRowOK 923076444540835 29 55 exceptions row55 = true := by decide

private def row56 : List ℕ := [0, 3, 2, 11, 2, 2, 2, 13, 2, 2, 2, 2, 2, 2, 2, 148723, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid56 : tableRowOK 923076444540835 29 56 exceptions row56 = true := by decide

private def row57 : List ℕ := [0, 2, 17, 2, 7079, 3, 3, 2, 11, 11, 19, 19, 13, 19, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 29, 29, 11]
private theorem valid57 : tableRowOK 923076444540835 29 57 exceptions row57 = true := by decide

private def row58 : List ℕ := [0, 5, 2, 7, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid58 : tableRowOK 923076444540835 29 58 exceptions row58 = true := by decide

private def row59 : List ℕ := [0, 11, 2, 3, 2, 2, 2, 5, 2, 2, 2, 2, 2, 2, 2, 7, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid59 : tableRowOK 923076444540835 29 59 exceptions row59 = true := by decide

private def row60 : List ℕ := [0, 2, 11, 2, 7, 7, 31, 2, 5, 636613, 73, 3, 3, 3, 5, 2, 5, 5, 5, 5, 5, 5, 5, 5, 17, 7, 7, 7, 5]
private theorem valid60 : tableRowOK 923076444540835 29 60 exceptions row60 = true := by decide

private def row61 : List ℕ := [0, 11, 2, 3, 2, 2, 2, 5, 2, 2, 2, 2, 2, 2, 2, 257, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid61 : tableRowOK 923076444540835 29 61 exceptions row61 = true := by decide

private def row62 : List ℕ := [0, 11, 2, 3, 2, 2, 2, 5, 2, 2, 2, 2, 2, 2, 2, 19, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid62 : tableRowOK 923076444540835 29 62 exceptions row62 = true := by decide

private def row63 : List ℕ := [0, 2, 4342333, 2, 4801, 3, 3, 2, 11, 11, 7, 13, 17, 17, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 11]
private theorem valid63 : tableRowOK 923076444540835 29 63 exceptions row63 = true := by decide

private def row64 : List ℕ := [0, 3, 2, 13, 2, 2, 2, 17, 2, 2, 2, 2, 2, 2, 2, 43, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid64 : tableRowOK 923076444540835 29 64 exceptions row64 = true := by decide

private def row65 : List ℕ := [0, 4289, 2, 5, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid65 : tableRowOK 923076444540835 29 65 exceptions row65 = true := by decide

private def row66 : List ℕ := [0, 2, 5, 2, 29531, 3, 3, 2, 37, 5, 7, 4219, 5, 233, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 19, 31]
private theorem valid66 : tableRowOK 923076444540835 29 66 exceptions row66 = true := by decide

private def row67 : List ℕ := [0, 16280827, 2, 3, 2, 2, 2, 7, 2, 2, 2, 2, 2, 2, 2, 83, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid67 : tableRowOK 923076444540835 29 67 exceptions row67 = true := by decide

private def row68 : List ℕ := [0, 3, 2, 19, 2, 2, 2, 5, 2, 2, 2, 2, 2, 2, 2, 43, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid68 : tableRowOK 923076444540835 29 68 exceptions row68 = true := by decide

private def row69 : List ℕ := [0, 2, 3, 2, 3, 41, 7, 2, 3, 3, 3, 5, 19, 19, 7, 2, 19, 19, 29, 29, 29, 7, 7, 29, 11, 29, 3, 3, 3]
private theorem valid69 : tableRowOK 923076444540835 29 69 exceptions row69 = true := by decide

private def row70 : List ℕ := [0, 17, 2, 3, 2, 2, 2, 13, 2, 2, 2, 2, 2, 2, 2, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid70 : tableRowOK 923076444540835 29 70 exceptions row70 = true := by decide

private def row71 : List ℕ := [0, 5, 2, 7, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid71 : tableRowOK 923076444540835 29 71 exceptions row71 = true := by decide

private def row72 : List ℕ := [0, 2, 19, 2, 13, 7369, 137, 2, 23, 7, 5, 3, 3, 3, 17, 2, 29, 29, 29, 19, 7, 29, 29, 29, 11, 23, 17, 17, 17]
private theorem valid72 : tableRowOK 923076444540835 29 72 exceptions row72 = true := by decide

private def row73 : List ℕ := [0, 19, 2, 7, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0]
private theorem valid73 : tableRowOK 923076444540835 29 73 exceptions row73 = true := by decide

theorem count_le : a 923076444540835 ≤ 3 := by
  have hF : 923076444540835 < Nat.fib 74 := by rw [← Nat.fastFib_eq]; decide
  have hC : 923076444540835 < catalan 29 := by rw [← catalanValue_eq]; decide
  have hsize : exceptions.toFinset.card ≤ 3 := by decide
  refine (a_le_exception_card 923076444540835 74 29 exceptions.toFinset hF hC ?_).trans hsize
  intro s hs hS t ht hT
  interval_cases s
  · exact row_covers 923076444540835 29 2 exceptions row2 valid2 (by decide) t ht hT
  · exact row_covers 923076444540835 29 3 exceptions row3 valid3 (by decide) t ht hT
  · exact row_covers 923076444540835 29 4 exceptions row4 valid4 (by decide) t ht hT
  · exact row_covers 923076444540835 29 5 exceptions row5 valid5 (by decide) t ht hT
  · exact row_covers 923076444540835 29 6 exceptions row6 valid6 (by decide) t ht hT
  · exact row_covers 923076444540835 29 7 exceptions row7 valid7 (by decide) t ht hT
  · exact row_covers 923076444540835 29 8 exceptions row8 valid8 (by decide) t ht hT
  · exact row_covers 923076444540835 29 9 exceptions row9 valid9 (by decide) t ht hT
  · exact row_covers 923076444540835 29 10 exceptions row10 valid10 (by decide) t ht hT
  · exact row_covers 923076444540835 29 11 exceptions row11 valid11 (by decide) t ht hT
  · exact row_covers 923076444540835 29 12 exceptions row12 valid12 (by decide) t ht hT
  · exact row_covers 923076444540835 29 13 exceptions row13 valid13 (by decide) t ht hT
  · exact row_covers 923076444540835 29 14 exceptions row14 valid14 (by decide) t ht hT
  · exact row_covers 923076444540835 29 15 exceptions row15 valid15 (by decide) t ht hT
  · exact row_covers 923076444540835 29 16 exceptions row16 valid16 (by decide) t ht hT
  · exact row_covers 923076444540835 29 17 exceptions row17 valid17 (by decide) t ht hT
  · exact row_covers 923076444540835 29 18 exceptions row18 valid18 (by decide) t ht hT
  · exact row_covers 923076444540835 29 19 exceptions row19 valid19 (by decide) t ht hT
  · exact row_covers 923076444540835 29 20 exceptions row20 valid20 (by decide) t ht hT
  · exact row_covers 923076444540835 29 21 exceptions row21 valid21 (by decide) t ht hT
  · exact row_covers 923076444540835 29 22 exceptions row22 valid22 (by decide) t ht hT
  · exact row_covers 923076444540835 29 23 exceptions row23 valid23 (by decide) t ht hT
  · exact row_covers 923076444540835 29 24 exceptions row24 valid24 (by decide) t ht hT
  · exact row_covers 923076444540835 29 25 exceptions row25 valid25 (by decide) t ht hT
  · exact row_covers 923076444540835 29 26 exceptions row26 valid26 (by decide) t ht hT
  · exact row_covers 923076444540835 29 27 exceptions row27 valid27 (by decide) t ht hT
  · exact row_covers 923076444540835 29 28 exceptions row28 valid28 (by decide) t ht hT
  · exact row_covers 923076444540835 29 29 exceptions row29 valid29 (by decide) t ht hT
  · exact row_covers 923076444540835 29 30 exceptions row30 valid30 (by decide) t ht hT
  · exact row_covers 923076444540835 29 31 exceptions row31 valid31 (by decide) t ht hT
  · exact row_covers 923076444540835 29 32 exceptions row32 valid32 (by decide) t ht hT
  · exact row_covers 923076444540835 29 33 exceptions row33 valid33 (by decide) t ht hT
  · exact row_covers 923076444540835 29 34 exceptions row34 valid34 (by decide) t ht hT
  · exact row_covers 923076444540835 29 35 exceptions row35 valid35 (by decide) t ht hT
  · exact row_covers 923076444540835 29 36 exceptions row36 valid36 (by decide) t ht hT
  · exact row_covers 923076444540835 29 37 exceptions row37 valid37 (by decide) t ht hT
  · exact row_covers 923076444540835 29 38 exceptions row38 valid38 (by decide) t ht hT
  · exact row_covers 923076444540835 29 39 exceptions row39 valid39 (by decide) t ht hT
  · exact row_covers 923076444540835 29 40 exceptions row40 valid40 (by decide) t ht hT
  · exact row_covers 923076444540835 29 41 exceptions row41 valid41 (by decide) t ht hT
  · exact row_covers 923076444540835 29 42 exceptions row42 valid42 (by decide) t ht hT
  · exact row_covers 923076444540835 29 43 exceptions row43 valid43 (by decide) t ht hT
  · exact row_covers 923076444540835 29 44 exceptions row44 valid44 (by decide) t ht hT
  · exact row_covers 923076444540835 29 45 exceptions row45 valid45 (by decide) t ht hT
  · exact row_covers 923076444540835 29 46 exceptions row46 valid46 (by decide) t ht hT
  · exact row_covers 923076444540835 29 47 exceptions row47 valid47 (by decide) t ht hT
  · exact row_covers 923076444540835 29 48 exceptions row48 valid48 (by decide) t ht hT
  · exact row_covers 923076444540835 29 49 exceptions row49 valid49 (by decide) t ht hT
  · exact row_covers 923076444540835 29 50 exceptions row50 valid50 (by decide) t ht hT
  · exact row_covers 923076444540835 29 51 exceptions row51 valid51 (by decide) t ht hT
  · exact row_covers 923076444540835 29 52 exceptions row52 valid52 (by decide) t ht hT
  · exact row_covers 923076444540835 29 53 exceptions row53 valid53 (by decide) t ht hT
  · exact row_covers 923076444540835 29 54 exceptions row54 valid54 (by decide) t ht hT
  · exact row_covers 923076444540835 29 55 exceptions row55 valid55 (by decide) t ht hT
  · exact row_covers 923076444540835 29 56 exceptions row56 valid56 (by decide) t ht hT
  · exact row_covers 923076444540835 29 57 exceptions row57 valid57 (by decide) t ht hT
  · exact row_covers 923076444540835 29 58 exceptions row58 valid58 (by decide) t ht hT
  · exact row_covers 923076444540835 29 59 exceptions row59 valid59 (by decide) t ht hT
  · exact row_covers 923076444540835 29 60 exceptions row60 valid60 (by decide) t ht hT
  · exact row_covers 923076444540835 29 61 exceptions row61 valid61 (by decide) t ht hT
  · exact row_covers 923076444540835 29 62 exceptions row62 valid62 (by decide) t ht hT
  · exact row_covers 923076444540835 29 63 exceptions row63 valid63 (by decide) t ht hT
  · exact row_covers 923076444540835 29 64 exceptions row64 valid64 (by decide) t ht hT
  · exact row_covers 923076444540835 29 65 exceptions row65 valid65 (by decide) t ht hT
  · exact row_covers 923076444540835 29 66 exceptions row66 valid66 (by decide) t ht hT
  · exact row_covers 923076444540835 29 67 exceptions row67 valid67 (by decide) t ht hT
  · exact row_covers 923076444540835 29 68 exceptions row68 valid68 (by decide) t ht hT
  · exact row_covers 923076444540835 29 69 exceptions row69 valid69 (by decide) t ht hT
  · exact row_covers 923076444540835 29 70 exceptions row70 valid70 (by decide) t ht hT
  · exact row_covers 923076444540835 29 71 exceptions row71 valid71 (by decide) t ht hT
  · exact row_covers 923076444540835 29 72 exceptions row72 valid72 (by decide) t ht hT
  · exact row_covers 923076444540835 29 73 exceptions row73 valid73 (by decide) t ht hT

end HouZengUpperN923076444540835
