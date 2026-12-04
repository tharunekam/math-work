import BoundedCount

namespace HouZengUpperN436077899932483

open HouZengCertificate OMA.S_oeis_a154404

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

private def exceptions : List (ℕ × ℕ) := [(22, 15), (30, 11), (54, 23)]

private def row2 : List ℕ := [0, 19, 2, 11, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid2 : tableRowOK 436077899932483 29 2 exceptions row2 = true := by decide

private def row3 : List ℕ := [0, 2, 3, 2, 3, 359, 59, 2, 3, 3, 3, 5, 19, 11, 19, 2, 19, 7, 29, 29, 29, 29, 29, 29, 7, 29, 3, 3, 3]
private theorem valid3 : tableRowOK 436077899932483 29 3 exceptions row3 = true := by decide

private def row4 : List ℕ := [0, 3, 2, 5, 2, 2, 2, 13, 2, 2, 2, 2, 2, 2, 2, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid4 : tableRowOK 436077899932483 29 4 exceptions row4 = true := by decide

private def row5 : List ℕ := [0, 11, 2, 3, 2, 2, 2, 131, 2, 2, 2, 2, 2, 2, 2, 7, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid5 : tableRowOK 436077899932483 29 5 exceptions row5 = true := by decide

private def row6 : List ℕ := [0, 2, 3, 2, 3, 11, 58367, 2, 3, 3, 3, 2293, 41, 5, 5, 2, 5, 5, 5, 5, 5, 5, 5, 5, 283, 103, 3, 3, 3]
private theorem valid6 : tableRowOK 436077899932483 29 6 exceptions row6 = true := by decide

private def row7 : List ℕ := [0, 163, 2, 5, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid7 : tableRowOK 436077899932483 29 7 exceptions row7 = true := by decide

private def row8 : List ℕ := [0, 3, 2, 379, 2, 2, 2, 2671, 2, 2, 2, 2, 2, 2, 2, 19, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid8 : tableRowOK 436077899932483 29 8 exceptions row8 = true := by decide

private def row9 : List ℕ := [0, 2, 3571, 2, 5, 3, 3, 2, 23, 17, 17, 17, 17, 17, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 5, 17]
private theorem valid9 : tableRowOK 436077899932483 29 9 exceptions row9 = true := by decide

private def row10 : List ℕ := [0, 113, 2, 7, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid10 : tableRowOK 436077899932483 29 10 exceptions row10 = true := by decide

private def row11 : List ℕ := [0, 25453, 2, 3, 2, 2, 2, 5, 2, 2, 2, 2, 2, 2, 2, 7, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid11 : tableRowOK 436077899932483 29 11 exceptions row11 = true := by decide

private def row12 : List ℕ := [0, 2, 13, 2, 5, 7, 13, 2, 1697, 23, 131, 3, 3, 3, 13, 2, 43, 13, 7, 7, 89, 47, 19, 17, 5, 7, 7, 5, 7]
private theorem valid12 : tableRowOK 436077899932483 29 12 exceptions row12 = true := by decide

private def row13 : List ℕ := [0, 29, 2, 3, 2, 2, 2, 7, 2, 2, 2, 2, 2, 2, 2, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid13 : tableRowOK 436077899932483 29 13 exceptions row13 = true := by decide

private def row14 : List ℕ := [0, 5, 2, 3, 2, 2, 2, 41, 2, 2, 2, 2, 2, 2, 2, 31, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid14 : tableRowOK 436077899932483 29 14 exceptions row14 = true := by decide

private def row15 : List ℕ := [0, 2, 17, 2, 2473, 3, 3, 2, 17, 199, 7, 19, 19, 19, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 277, 419, 139]
private theorem valid15 : tableRowOK 436077899932483 29 15 exceptions row15 = true := by decide

private def row16 : List ℕ := [0, 3, 2, 163, 2, 2, 2, 371843, 2, 2, 2, 2, 2, 2, 2, 13, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid16 : tableRowOK 436077899932483 29 16 exceptions row16 = true := by decide

private def row17 : List ℕ := [0, 5, 2, 13, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid17 : tableRowOK 436077899932483 29 17 exceptions row17 = true := by decide

private def row18 : List ℕ := [0, 2, 19, 2, 5, 3, 3, 2, 103, 17, 7, 17, 17, 17, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 11, 5, 17]
private theorem valid18 : tableRowOK 436077899932483 29 18 exceptions row18 = true := by decide

private def row19 : List ℕ := [0, 17, 2, 3, 2, 2, 2, 7, 2, 2, 2, 2, 2, 2, 2, 43, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid19 : tableRowOK 436077899932483 29 19 exceptions row19 = true := by decide

private def row20 : List ℕ := [0, 3, 2, 5159447, 2, 2, 2, 29, 2, 2, 2, 2, 2, 2, 2, 11, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid20 : tableRowOK 436077899932483 29 20 exceptions row20 = true := by decide

private def row21 : List ℕ := [0, 2, 3, 2, 3, 5, 5, 2, 3, 3, 3, 19, 5, 19, 7, 2, 19, 17, 17, 31, 31, 7, 7, 31, 31, 5, 3, 3, 3]
private theorem valid21 : tableRowOK 436077899932483 29 21 exceptions row21 = true := by decide

private def row22 : List ℕ := [0, 1301, 2, 3, 2, 2, 2, 929, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid22 : tableRowOK 436077899932483 29 22 exceptions row22 = true := by decide

private def row23 : List ℕ := [0, 5, 2, 7, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid23 : tableRowOK 436077899932483 29 23 exceptions row23 = true := by decide

private def row24 : List ℕ := [0, 2, 107, 2, 11, 17, 3461, 2, 5, 7, 29, 3, 3, 3, 5, 2, 5, 5, 5, 5, 5, 5, 5, 5, 17, 1251791, 13, 13, 5]
private theorem valid24 : tableRowOK 436077899932483 29 24 exceptions row24 = true := by decide

private def row25 : List ℕ := [0, 11, 2, 7, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid25 : tableRowOK 436077899932483 29 25 exceptions row25 = true := by decide

private def row26 : List ℕ := [0, 101869, 2, 5, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid26 : tableRowOK 436077899932483 29 26 exceptions row26 = true := by decide

private def row27 : List ℕ := [0, 2, 3, 2, 3, 263, 7, 2, 3, 3, 3, 17, 17, 5, 5, 2, 5, 5, 5, 5, 5, 5, 5, 5, 2417, 31891, 3, 3, 3]
private theorem valid27 : tableRowOK 436077899932483 29 27 exceptions row27 = true := by decide

private def row28 : List ℕ := [0, 3, 2, 2642789, 2, 2, 2, 17, 2, 2, 2, 2, 2, 2, 2, 10093, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid28 : tableRowOK 436077899932483 29 28 exceptions row28 = true := by decide

private def row29 : List ℕ := [0, 29, 2, 3, 2, 2, 2, 5, 2, 2, 2, 2, 2, 2, 2, 14858317, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid29 : tableRowOK 436077899932483 29 29 exceptions row29 = true := by decide

private def row30 : List ℕ := [0, 2, 3, 2, 3, 17, 13, 2, 3, 3, 3, 0, 23, 13, 13, 2, 7, 13, 23, 23, 23, 23, 11, 7, 17, 41, 3, 3, 3]
private theorem valid30 : tableRowOK 436077899932483 29 30 exceptions row30 = true := by decide

private def row31 : List ℕ := [0, 13, 2, 11, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid31 : tableRowOK 436077899932483 29 31 exceptions row31 = true := by decide

private def row32 : List ℕ := [0, 3, 2, 11, 2, 2, 2, 5, 2, 2, 2, 2, 2, 2, 2, 277297, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid32 : tableRowOK 436077899932483 29 32 exceptions row32 = true := by decide

private def row33 : List ℕ := [0, 2, 14136179, 2, 41, 3, 3, 2, 5, 20521, 7, 19, 19, 5, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 103141, 53, 5]
private theorem valid33 : tableRowOK 436077899932483 29 33 exceptions row33 = true := by decide

private def row34 : List ℕ := [0, 5, 2, 73, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid34 : tableRowOK 436077899932483 29 34 exceptions row34 = true := by decide

private def row35 : List ℕ := [0, 11, 2, 3, 2, 2, 2, 7, 2, 2, 2, 2, 2, 2, 2, 31, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid35 : tableRowOK 436077899932483 29 35 exceptions row35 = true := by decide

private def row36 : List ℕ := [0, 2, 19, 2, 37, 11, 5813, 2, 43, 17, 5, 3, 3, 3, 17, 2, 179, 83, 457, 19, 19, 47, 211, 4217, 5441, 6063091, 17, 17, 17]
private theorem valid36 : tableRowOK 436077899932483 29 36 exceptions row36 = true := by decide

private def row37 : List ℕ := [0, 5, 2, 3, 2, 2, 2, 401, 2, 2, 2, 2, 2, 2, 2, 7, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid37 : tableRowOK 436077899932483 29 37 exceptions row37 = true := by decide

private def row38 : List ℕ := [0, 19, 2, 3, 2, 2, 2, 5, 2, 2, 2, 2, 2, 2, 2, 77351, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid38 : tableRowOK 436077899932483 29 38 exceptions row38 = true := by decide

private def row39 : List ℕ := [0, 2, 5, 2, 1063, 3, 3, 2, 23, 5, 19, 19, 5, 19, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 29, 31]
private theorem valid39 : tableRowOK 436077899932483 29 39 exceptions row39 = true := by decide

private def row40 : List ℕ := [0, 3, 2, 73, 2, 2, 2, 2281, 2, 2, 2, 2, 2, 2, 2, 11, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid40 : tableRowOK 436077899932483 29 40 exceptions row40 = true := by decide

private def row41 : List ℕ := [0, 29, 2, 7, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid41 : tableRowOK 436077899932483 29 41 exceptions row41 = true := by decide

private def row42 : List ℕ := [0, 2, 5, 2, 31, 3, 3, 2, 7393, 5, 821, 1518871, 5, 23, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 687403, 383]
private theorem valid42 : tableRowOK 436077899932483 29 42 exceptions row42 = true := by decide

private def row43 : List ℕ := [0, 5, 2, 3, 2, 2, 2, 17, 2, 2, 2, 2, 2, 2, 2, 7, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid43 : tableRowOK 436077899932483 29 43 exceptions row43 = true := by decide

private def row44 : List ℕ := [0, 3, 2, 5, 2, 2, 2, 349, 2, 2, 2, 2, 2, 2, 2, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid44 : tableRowOK 436077899932483 29 44 exceptions row44 = true := by decide

private def row45 : List ℕ := [0, 2, 3, 2, 3, 1759, 139, 2, 3, 3, 3, 17, 17, 17, 17, 2, 29, 7, 29, 29, 29, 29, 29, 29, 7, 29, 3, 3, 3]
private theorem valid45 : tableRowOK 436077899932483 29 45 exceptions row45 = true := by decide

private def row46 : List ℕ := [0, 337, 2, 3, 2, 2, 2, 41, 2, 2, 2, 2, 2, 2, 2, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid46 : tableRowOK 436077899932483 29 46 exceptions row46 = true := by decide

private def row47 : List ℕ := [0, 811, 2, 5, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid47 : tableRowOK 436077899932483 29 47 exceptions row47 = true := by decide

private def row48 : List ℕ := [0, 2, 5, 2, 131, 5, 5, 2, 5005981, 5, 8619551, 3, 3, 3, 1013, 2, 11, 83, 71, 3739, 7, 15187, 19, 17, 1207903, 5, 5, 19, 23]
private theorem valid48 : tableRowOK 436077899932483 29 48 exceptions row48 = true := by decide

private def row49 : List ℕ := [0, 67, 2, 11, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid49 : tableRowOK 436077899932483 29 49 exceptions row49 = true := by decide

private def row50 : List ℕ := [0, 121139, 2, 19, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid50 : tableRowOK 436077899932483 29 50 exceptions row50 = true := by decide

private def row51 : List ℕ := [0, 2, 3, 2, 3, 167, 157, 2, 3, 3, 3, 19, 19, 19, 19, 2, 19, 7, 17, 31, 31, 31, 31, 31, 5, 31, 3, 3, 3]
private theorem valid51 : tableRowOK 436077899932483 29 51 exceptions row51 = true := by decide

private def row52 : List ℕ := [0, 3, 2, 11, 2, 2, 2, 5, 2, 2, 2, 2, 2, 2, 2, 59, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid52 : tableRowOK 436077899932483 29 52 exceptions row52 = true := by decide

private def row53 : List ℕ := [0, 13, 2, 3, 2, 2, 2, 1440079, 2, 2, 2, 2, 2, 2, 2, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid53 : tableRowOK 436077899932483 29 53 exceptions row53 = true := by decide

private def row54 : List ℕ := [0, 2, 3, 2, 3, 31, 1459, 2, 3, 3, 3, 5, 17, 17, 17, 2, 107, 59, 317, 13, 19, 181, 787, 0, 47, 47, 3, 3, 3]
private theorem valid54 : tableRowOK 436077899932483 29 54 exceptions row54 = true := by decide

private def row55 : List ℕ := [0, 11, 2, 7, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid55 : tableRowOK 436077899932483 29 55 exceptions row55 = true := by decide

private def row56 : List ℕ := [0, 3, 2, 79, 2, 2, 2, 2659, 2, 2, 2, 2, 2, 2, 2, 2108497, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid56 : tableRowOK 436077899932483 29 56 exceptions row56 = true := by decide

private def row57 : List ℕ := [0, 2, 13, 2, 1233241, 3, 3, 2, 17, 37, 5, 5, 19, 11, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 227, 3709, 59]
private theorem valid57 : tableRowOK 436077899932483 29 57 exceptions row57 = true := by decide

private def row58 : List ℕ := [0, 29, 2, 7, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid58 : tableRowOK 436077899932483 29 58 exceptions row58 = true := by decide

private def row59 : List ℕ := [0, 13, 2, 3, 2, 2, 2, 61, 2, 2, 2, 2, 2, 2, 2, 7, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid59 : tableRowOK 436077899932483 29 59 exceptions row59 = true := by decide

private def row60 : List ℕ := [0, 2, 419, 2, 7, 7, 397, 2, 13, 13, 13, 3, 3, 3, 677, 2, 73, 71, 7, 7, 13, 13, 11, 11, 13, 7, 7, 7, 7]
private theorem valid60 : tableRowOK 436077899932483 29 60 exceptions row60 = true := by decide

private def row61 : List ℕ := [0, 137, 2, 3, 2, 2, 2, 7, 2, 2, 2, 2, 2, 2, 2, 97, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid61 : tableRowOK 436077899932483 29 61 exceptions row61 = true := by decide

private def row62 : List ℕ := [0, 4580941, 2, 3, 2, 2, 2, 17, 2, 2, 2, 2, 2, 2, 2, 19, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid62 : tableRowOK 436077899932483 29 62 exceptions row62 = true := by decide

private def row63 : List ℕ := [0, 2, 73, 2, 586433, 3, 3, 2, 773, 17, 5, 5, 17, 11, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17]
private theorem valid63 : tableRowOK 436077899932483 29 63 exceptions row63 = true := by decide

private def row64 : List ℕ := [0, 3, 2, 5, 2, 2, 2, 17, 2, 2, 2, 2, 2, 2, 2, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid64 : tableRowOK 436077899932483 29 64 exceptions row64 = true := by decide

private def row65 : List ℕ := [0, 11, 2, 23, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid65 : tableRowOK 436077899932483 29 65 exceptions row65 = true := by decide

private def row66 : List ℕ := [0, 2, 181, 2, 15897523, 3, 3, 2, 5, 13, 7, 13, 131, 5, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 23509, 19, 5]
private theorem valid66 : tableRowOK 436077899932483 29 66 exceptions row66 = true := by decide

private def row67 : List ℕ := [0, 131, 2, 3, 2, 2, 2, 7, 2, 2, 2, 2, 2, 2, 2, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid67 : tableRowOK 436077899932483 29 67 exceptions row67 = true := by decide

private def row68 : List ℕ := [0, 3, 2, 19, 2, 2, 2, 2160283, 2, 2, 2, 2, 2, 2, 2, 421, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid68 : tableRowOK 436077899932483 29 68 exceptions row68 = true := by decide

private def row69 : List ℕ := [0, 2, 3, 2, 3, 67, 7, 2, 3, 3, 3, 19, 19, 19, 7, 2, 19, 19, 31, 13, 31, 7, 7, 31, 5, 31, 3, 3, 3]
private theorem valid69 : tableRowOK 436077899932483 29 69 exceptions row69 = true := by decide

private def row70 : List ℕ := [0, 17, 2, 3, 2, 2, 2, 53, 2, 2, 2, 2, 2, 2, 2, 11, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0]
private theorem valid70 : tableRowOK 436077899932483 29 70 exceptions row70 = true := by decide

private def row71 : List ℕ := [0, 19, 2, 7, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0]
private theorem valid71 : tableRowOK 436077899932483 29 71 exceptions row71 = true := by decide

theorem count_le : a 436077899932483 ≤ 3 := by
  have hF : 436077899932483 < Nat.fib 72 := by rw [← Nat.fastFib_eq]; decide
  have hC : 436077899932483 < catalan 29 := by rw [← catalanValue_eq]; decide
  have hsize : exceptions.toFinset.card ≤ 3 := by decide
  refine (a_le_exception_card 436077899932483 72 29 exceptions.toFinset hF hC ?_).trans hsize
  intro s hs hS t ht hT
  interval_cases s
  · exact row_covers 436077899932483 29 2 exceptions row2 valid2 (by decide) t ht hT
  · exact row_covers 436077899932483 29 3 exceptions row3 valid3 (by decide) t ht hT
  · exact row_covers 436077899932483 29 4 exceptions row4 valid4 (by decide) t ht hT
  · exact row_covers 436077899932483 29 5 exceptions row5 valid5 (by decide) t ht hT
  · exact row_covers 436077899932483 29 6 exceptions row6 valid6 (by decide) t ht hT
  · exact row_covers 436077899932483 29 7 exceptions row7 valid7 (by decide) t ht hT
  · exact row_covers 436077899932483 29 8 exceptions row8 valid8 (by decide) t ht hT
  · exact row_covers 436077899932483 29 9 exceptions row9 valid9 (by decide) t ht hT
  · exact row_covers 436077899932483 29 10 exceptions row10 valid10 (by decide) t ht hT
  · exact row_covers 436077899932483 29 11 exceptions row11 valid11 (by decide) t ht hT
  · exact row_covers 436077899932483 29 12 exceptions row12 valid12 (by decide) t ht hT
  · exact row_covers 436077899932483 29 13 exceptions row13 valid13 (by decide) t ht hT
  · exact row_covers 436077899932483 29 14 exceptions row14 valid14 (by decide) t ht hT
  · exact row_covers 436077899932483 29 15 exceptions row15 valid15 (by decide) t ht hT
  · exact row_covers 436077899932483 29 16 exceptions row16 valid16 (by decide) t ht hT
  · exact row_covers 436077899932483 29 17 exceptions row17 valid17 (by decide) t ht hT
  · exact row_covers 436077899932483 29 18 exceptions row18 valid18 (by decide) t ht hT
  · exact row_covers 436077899932483 29 19 exceptions row19 valid19 (by decide) t ht hT
  · exact row_covers 436077899932483 29 20 exceptions row20 valid20 (by decide) t ht hT
  · exact row_covers 436077899932483 29 21 exceptions row21 valid21 (by decide) t ht hT
  · exact row_covers 436077899932483 29 22 exceptions row22 valid22 (by decide) t ht hT
  · exact row_covers 436077899932483 29 23 exceptions row23 valid23 (by decide) t ht hT
  · exact row_covers 436077899932483 29 24 exceptions row24 valid24 (by decide) t ht hT
  · exact row_covers 436077899932483 29 25 exceptions row25 valid25 (by decide) t ht hT
  · exact row_covers 436077899932483 29 26 exceptions row26 valid26 (by decide) t ht hT
  · exact row_covers 436077899932483 29 27 exceptions row27 valid27 (by decide) t ht hT
  · exact row_covers 436077899932483 29 28 exceptions row28 valid28 (by decide) t ht hT
  · exact row_covers 436077899932483 29 29 exceptions row29 valid29 (by decide) t ht hT
  · exact row_covers 436077899932483 29 30 exceptions row30 valid30 (by decide) t ht hT
  · exact row_covers 436077899932483 29 31 exceptions row31 valid31 (by decide) t ht hT
  · exact row_covers 436077899932483 29 32 exceptions row32 valid32 (by decide) t ht hT
  · exact row_covers 436077899932483 29 33 exceptions row33 valid33 (by decide) t ht hT
  · exact row_covers 436077899932483 29 34 exceptions row34 valid34 (by decide) t ht hT
  · exact row_covers 436077899932483 29 35 exceptions row35 valid35 (by decide) t ht hT
  · exact row_covers 436077899932483 29 36 exceptions row36 valid36 (by decide) t ht hT
  · exact row_covers 436077899932483 29 37 exceptions row37 valid37 (by decide) t ht hT
  · exact row_covers 436077899932483 29 38 exceptions row38 valid38 (by decide) t ht hT
  · exact row_covers 436077899932483 29 39 exceptions row39 valid39 (by decide) t ht hT
  · exact row_covers 436077899932483 29 40 exceptions row40 valid40 (by decide) t ht hT
  · exact row_covers 436077899932483 29 41 exceptions row41 valid41 (by decide) t ht hT
  · exact row_covers 436077899932483 29 42 exceptions row42 valid42 (by decide) t ht hT
  · exact row_covers 436077899932483 29 43 exceptions row43 valid43 (by decide) t ht hT
  · exact row_covers 436077899932483 29 44 exceptions row44 valid44 (by decide) t ht hT
  · exact row_covers 436077899932483 29 45 exceptions row45 valid45 (by decide) t ht hT
  · exact row_covers 436077899932483 29 46 exceptions row46 valid46 (by decide) t ht hT
  · exact row_covers 436077899932483 29 47 exceptions row47 valid47 (by decide) t ht hT
  · exact row_covers 436077899932483 29 48 exceptions row48 valid48 (by decide) t ht hT
  · exact row_covers 436077899932483 29 49 exceptions row49 valid49 (by decide) t ht hT
  · exact row_covers 436077899932483 29 50 exceptions row50 valid50 (by decide) t ht hT
  · exact row_covers 436077899932483 29 51 exceptions row51 valid51 (by decide) t ht hT
  · exact row_covers 436077899932483 29 52 exceptions row52 valid52 (by decide) t ht hT
  · exact row_covers 436077899932483 29 53 exceptions row53 valid53 (by decide) t ht hT
  · exact row_covers 436077899932483 29 54 exceptions row54 valid54 (by decide) t ht hT
  · exact row_covers 436077899932483 29 55 exceptions row55 valid55 (by decide) t ht hT
  · exact row_covers 436077899932483 29 56 exceptions row56 valid56 (by decide) t ht hT
  · exact row_covers 436077899932483 29 57 exceptions row57 valid57 (by decide) t ht hT
  · exact row_covers 436077899932483 29 58 exceptions row58 valid58 (by decide) t ht hT
  · exact row_covers 436077899932483 29 59 exceptions row59 valid59 (by decide) t ht hT
  · exact row_covers 436077899932483 29 60 exceptions row60 valid60 (by decide) t ht hT
  · exact row_covers 436077899932483 29 61 exceptions row61 valid61 (by decide) t ht hT
  · exact row_covers 436077899932483 29 62 exceptions row62 valid62 (by decide) t ht hT
  · exact row_covers 436077899932483 29 63 exceptions row63 valid63 (by decide) t ht hT
  · exact row_covers 436077899932483 29 64 exceptions row64 valid64 (by decide) t ht hT
  · exact row_covers 436077899932483 29 65 exceptions row65 valid65 (by decide) t ht hT
  · exact row_covers 436077899932483 29 66 exceptions row66 valid66 (by decide) t ht hT
  · exact row_covers 436077899932483 29 67 exceptions row67 valid67 (by decide) t ht hT
  · exact row_covers 436077899932483 29 68 exceptions row68 valid68 (by decide) t ht hT
  · exact row_covers 436077899932483 29 69 exceptions row69 valid69 (by decide) t ht hT
  · exact row_covers 436077899932483 29 70 exceptions row70 valid70 (by decide) t ht hT
  · exact row_covers 436077899932483 29 71 exceptions row71 valid71 (by decide) t ht hT

end HouZengUpperN436077899932483
