import BoundedCount

namespace HouZengUpperN166783506456973

open HouZengCertificate OMA.S_oeis_a154404

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

private def exceptions : List (ℕ × ℕ) := [(22, 7), (42, 8), (60, 17)]

private def row2 : List ℕ := [0, 19, 2, 241027, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid2 : tableRowOK 166783506456973 28 2 exceptions row2 = true := by decide

private def row3 : List ℕ := [0, 2, 3, 2, 3, 271, 14341, 2, 3, 3, 3, 5, 19, 19, 19, 2, 7, 19, 23, 23, 23, 11, 941, 7, 59, 11, 3, 3]
private theorem valid3 : tableRowOK 166783506456973 28 3 exceptions row3 = true := by decide

private def row4 : List ℕ := [0, 3, 2, 5, 2, 2, 2, 13, 2, 2, 2, 2, 2, 2, 2, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid4 : tableRowOK 166783506456973 28 4 exceptions row4 = true := by decide

private def row5 : List ℕ := [0, 241027, 2, 3, 2, 2, 2, 7, 2, 2, 2, 2, 2, 2, 2, 131, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid5 : tableRowOK 166783506456973 28 5 exceptions row5 = true := by decide

private def row6 : List ℕ := [0, 2, 3, 2, 3, 79, 7, 2, 3, 3, 3, 11, 11, 5, 5, 2, 5, 5, 5, 5, 5, 5, 5, 5, 31, 31, 3, 3]
private theorem valid6 : tableRowOK 166783506456973 28 6 exceptions row6 = true := by decide

private def row7 : List ℕ := [0, 7, 2, 5, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid7 : tableRowOK 166783506456973 28 7 exceptions row7 = true := by decide

private def row8 : List ℕ := [0, 3, 2, 1423, 2, 2, 2, 11, 2, 2, 2, 2, 2, 2, 2, 19, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid8 : tableRowOK 166783506456973 28 8 exceptions row8 = true := by decide

private def row9 : List ℕ := [0, 2, 4688147, 2, 5, 3, 3, 2, 1247693, 17, 17, 17, 17, 17, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 5]
private theorem valid9 : tableRowOK 166783506456973 28 9 exceptions row9 = true := by decide

private def row10 : List ℕ := [0, 7, 2, 373, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid10 : tableRowOK 166783506456973 28 10 exceptions row10 = true := by decide

private def row11 : List ℕ := [0, 97, 2, 3, 2, 2, 2, 5, 2, 2, 2, 2, 2, 2, 2, 577, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid11 : tableRowOK 166783506456973 28 11 exceptions row11 = true := by decide

private def row12 : List ℕ := [0, 2, 13, 2, 5, 11, 13, 2, 643, 263, 7, 3, 3, 3, 13, 2, 3554051, 13, 37, 179, 1907071, 1893481, 19, 17, 5, 4395623, 1327, 5]
private theorem valid12 : tableRowOK 166783506456973 28 12 exceptions row12 = true := by decide

private def row13 : List ℕ := [0, 1201, 2, 3, 2, 2, 2, 475879, 2, 2, 2, 2, 2, 2, 2, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid13 : tableRowOK 166783506456973 28 13 exceptions row13 = true := by decide

private def row14 : List ℕ := [0, 5, 2, 3, 2, 2, 2, 373, 2, 2, 2, 2, 2, 2, 2, 53, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid14 : tableRowOK 166783506456973 28 14 exceptions row14 = true := by decide

private def row15 : List ℕ := [0, 2, 17, 2, 12888521, 3, 3, 2, 17, 521, 19, 19, 19, 19, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 29, 29]
private theorem valid15 : tableRowOK 166783506456973 28 15 exceptions row15 = true := by decide

private def row16 : List ℕ := [0, 3, 2, 53, 2, 2, 2, 53, 2, 2, 2, 2, 2, 2, 2, 13, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid16 : tableRowOK 166783506456973 28 16 exceptions row16 = true := by decide

private def row17 : List ℕ := [0, 5, 2, 13, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid17 : tableRowOK 166783506456973 28 17 exceptions row17 = true := by decide

private def row18 : List ℕ := [0, 2, 19, 2, 5, 3, 3, 2, 11, 11, 17, 17, 17, 17, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 5]
private theorem valid18 : tableRowOK 166783506456973 28 18 exceptions row18 = true := by decide

private def row19 : List ℕ := [0, 17, 2, 3, 2, 2, 2, 101, 2, 2, 2, 2, 2, 2, 2, 1478353, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid19 : tableRowOK 166783506456973 28 19 exceptions row19 = true := by decide

private def row20 : List ℕ := [0, 3, 2, 73, 2, 2, 2, 61, 2, 2, 2, 2, 2, 2, 2, 59, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid20 : tableRowOK 166783506456973 28 20 exceptions row20 = true := by decide

private def row21 : List ℕ := [0, 2, 3, 2, 3, 5, 5, 2, 3, 3, 3, 19, 5, 19, 19, 2, 19, 7, 17, 73, 19997, 89, 67, 577, 7, 5, 3, 3]
private theorem valid21 : tableRowOK 166783506456973 28 21 exceptions row21 = true := by decide

private def row22 : List ℕ := [0, 23, 2, 3, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 7, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid22 : tableRowOK 166783506456973 28 22 exceptions row22 = true := by decide

private def row23 : List ℕ := [0, 5, 2, 17, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid23 : tableRowOK 166783506456973 28 23 exceptions row23 = true := by decide

private def row24 : List ℕ := [0, 2, 23, 2, 7, 7, 103, 2, 5, 89, 41, 3, 3, 3, 5, 2, 5, 5, 5, 5, 5, 5, 5, 5, 17, 7, 7, 7]
private theorem valid24 : tableRowOK 166783506456973 28 24 exceptions row24 = true := by decide

private def row25 : List ℕ := [0, 7, 2, 11, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid25 : tableRowOK 166783506456973 28 25 exceptions row25 = true := by decide

private def row26 : List ℕ := [0, 7, 2, 5, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid26 : tableRowOK 166783506456973 28 26 exceptions row26 = true := by decide

private def row27 : List ℕ := [0, 2, 3, 2, 3, 433, 13, 2, 3, 3, 3, 17, 17, 5, 5, 2, 5, 5, 5, 5, 5, 5, 5, 5, 7, 11, 3, 3]
private theorem valid27 : tableRowOK 166783506456973 28 27 exceptions row27 = true := by decide

private def row28 : List ℕ := [0, 3, 2, 23, 2, 2, 2, 11, 2, 2, 2, 2, 2, 2, 2, 131, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid28 : tableRowOK 166783506456973 28 28 exceptions row28 = true := by decide

private def row29 : List ℕ := [0, 302317, 2, 3, 2, 2, 2, 5, 2, 2, 2, 2, 2, 2, 2, 29, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid29 : tableRowOK 166783506456973 28 29 exceptions row29 = true := by decide

private def row30 : List ℕ := [0, 2, 3, 2, 3, 17, 13, 2, 3, 3, 3, 1789, 3014153, 13, 11, 2, 29, 13, 29, 29, 29, 29, 19, 29, 17, 29, 3, 3]
private theorem valid30 : tableRowOK 166783506456973 28 30 exceptions row30 = true := by decide

private def row31 : List ℕ := [0, 13, 2, 1019, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid31 : tableRowOK 166783506456973 28 31 exceptions row31 = true := by decide

private def row32 : List ℕ := [0, 3, 2, 19, 2, 2, 2, 5, 2, 2, 2, 2, 2, 2, 2, 23, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid32 : tableRowOK 166783506456973 28 32 exceptions row32 = true := by decide

private def row33 : List ℕ := [0, 2, 71, 2, 1280119, 3, 3, 2, 5, 313, 19, 19, 19, 5, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 73, 1875773]
private theorem valid33 : tableRowOK 166783506456973 28 33 exceptions row33 = true := by decide

private def row34 : List ℕ := [0, 5, 2, 31, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid34 : tableRowOK 166783506456973 28 34 exceptions row34 = true := by decide

private def row35 : List ℕ := [0, 19, 2, 3, 2, 2, 2, 41, 2, 2, 2, 2, 2, 2, 2, 53, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid35 : tableRowOK 166783506456973 28 35 exceptions row35 = true := by decide

private def row36 : List ℕ := [0, 2, 11, 2, 709, 199, 16927, 2, 29, 7, 5, 3, 3, 3, 17, 2, 31, 31, 31, 19, 7, 31, 31, 31, 31, 31, 17, 17]
private theorem valid36 : tableRowOK 166783506456973 28 36 exceptions row36 = true := by decide

private def row37 : List ℕ := [0, 5, 2, 3, 2, 2, 2, 7, 2, 2, 2, 2, 2, 2, 2, 37957, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid37 : tableRowOK 166783506456973 28 37 exceptions row37 = true := by decide

private def row38 : List ℕ := [0, 19, 2, 3, 2, 2, 2, 5, 2, 2, 2, 2, 2, 2, 2, 7, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid38 : tableRowOK 166783506456973 28 38 exceptions row38 = true := by decide

private def row39 : List ℕ := [0, 2, 5, 2, 23, 3, 3, 2, 179, 5, 19, 19, 5, 19, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 59]
private theorem valid39 : tableRowOK 166783506456973 28 39 exceptions row39 = true := by decide

private def row40 : List ℕ := [0, 3, 2, 2377, 2, 2, 2, 9622103, 2, 2, 2, 2, 2, 2, 2, 23, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid40 : tableRowOK 166783506456973 28 40 exceptions row40 = true := by decide

private def row41 : List ℕ := [0, 7, 2, 139, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid41 : tableRowOK 166783506456973 28 41 exceptions row41 = true := by decide

private def row42 : List ℕ := [0, 2, 5, 2, 1211921, 3, 3, 2, 0, 5, 439, 3137, 5, 211, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 53]
private theorem valid42 : tableRowOK 166783506456973 28 42 exceptions row42 = true := by decide

private def row43 : List ℕ := [0, 5, 2, 3, 2, 2, 2, 7, 2, 2, 2, 2, 2, 2, 2, 13, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid43 : tableRowOK 166783506456973 28 43 exceptions row43 = true := by decide

private def row44 : List ℕ := [0, 3, 2, 5, 2, 2, 2, 359, 2, 2, 2, 2, 2, 2, 2, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid44 : tableRowOK 166783506456973 28 44 exceptions row44 = true := by decide

private def row45 : List ℕ := [0, 2, 3, 2, 3, 2557, 907, 2, 3, 3, 3, 17, 17, 17, 17, 2, 7, 23, 23, 23, 23, 23, 107, 7, 97, 1367, 3, 3]
private theorem valid45 : tableRowOK 166783506456973 28 45 exceptions row45 = true := by decide

private def row46 : List ℕ := [0, 7, 2, 3, 2, 2, 2, 71, 2, 2, 2, 2, 2, 2, 2, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid46 : tableRowOK 166783506456973 28 46 exceptions row46 = true := by decide

private def row47 : List ℕ := [0, 23, 2, 5, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid47 : tableRowOK 166783506456973 28 47 exceptions row47 = true := by decide

private def row48 : List ℕ := [0, 2, 5, 2, 7, 5, 5, 2, 11, 5, 97, 3, 3, 3, 67, 2, 383821, 11, 7, 7, 11, 677, 19, 17, 23, 5, 5, 7]
private theorem valid48 : tableRowOK 166783506456973 28 48 exceptions row48 = true := by decide

private def row49 : List ℕ := [0, 23, 2, 17, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid49 : tableRowOK 166783506456973 28 49 exceptions row49 = true := by decide

private def row50 : List ℕ := [0, 23, 2, 19, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid50 : tableRowOK 166783506456973 28 50 exceptions row50 = true := by decide

private def row51 : List ℕ := [0, 2, 3, 2, 3, 11, 33629, 2, 3, 3, 3, 19, 19, 19, 19, 2, 7, 17, 17, 23, 23, 23, 677, 7, 5, 7129, 3, 3]
private theorem valid51 : tableRowOK 166783506456973 28 51 exceptions row51 = true := by decide

private def row52 : List ℕ := [0, 3, 2, 37, 2, 2, 2, 5, 2, 2, 2, 2, 2, 2, 2, 31, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid52 : tableRowOK 166783506456973 28 52 exceptions row52 = true := by decide

private def row53 : List ℕ := [0, 13, 2, 3, 2, 2, 2, 7, 2, 2, 2, 2, 2, 2, 2, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid53 : tableRowOK 166783506456973 28 53 exceptions row53 = true := by decide

private def row54 : List ℕ := [0, 2, 3, 2, 3, 76231, 7, 2, 3, 3, 3, 5, 17, 17, 7, 2, 11, 83, 41, 13, 19, 7, 7, 4864789, 53507, 61, 3, 3]
private theorem valid54 : tableRowOK 166783506456973 28 54 exceptions row54 = true := by decide

private def row55 : List ℕ := [0, 7, 2, 11, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid55 : tableRowOK 166783506456973 28 55 exceptions row55 = true := by decide

private def row56 : List ℕ := [0, 3, 2, 59, 2, 2, 2, 1583, 2, 2, 2, 2, 2, 2, 2, 101, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid56 : tableRowOK 166783506456973 28 56 exceptions row56 = true := by decide

private def row57 : List ℕ := [0, 2, 13, 2, 23, 3, 3, 2, 17, 792629, 5, 5, 19, 13, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 29, 29]
private theorem valid57 : tableRowOK 166783506456973 28 57 exceptions row57 = true := by decide

private def row58 : List ℕ := [0, 7, 2, 139, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid58 : tableRowOK 166783506456973 28 58 exceptions row58 = true := by decide

private def row59 : List ℕ := [0, 13, 2, 3, 2, 2, 2, 7, 2, 2, 2, 2, 2, 2, 2, 73, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid59 : tableRowOK 166783506456973 28 59 exceptions row59 = true := by decide

private def row60 : List ℕ := [0, 2, 1873, 2, 461, 17, 31, 2, 13, 13, 7, 3, 3, 3, 11, 2, 61, 0, 43, 7850963, 13, 13, 13, 13, 13, 59, 877, 11]
private theorem valid60 : tableRowOK 166783506456973 28 60 exceptions row60 = true := by decide

private def row61 : List ℕ := [0, 613, 2, 3, 2, 2, 2, 127, 2, 2, 2, 2, 2, 2, 2, 67, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid61 : tableRowOK 166783506456973 28 61 exceptions row61 = true := by decide

private def row62 : List ℕ := [0, 7, 2, 3, 2, 2, 2, 17, 2, 2, 2, 2, 2, 2, 2, 19, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid62 : tableRowOK 166783506456973 28 62 exceptions row62 = true := by decide

private def row63 : List ℕ := [0, 2, 523, 2, 151, 3, 3, 2, 37, 17, 5, 5, 17, 17, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17]
private theorem valid63 : tableRowOK 166783506456973 28 63 exceptions row63 = true := by decide

private def row64 : List ℕ := [0, 3, 2, 5, 2, 2, 2, 17, 2, 2, 2, 2, 2, 2, 2, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid64 : tableRowOK 166783506456973 28 64 exceptions row64 = true := by decide

private def row65 : List ℕ := [0, 67, 2, 11, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid65 : tableRowOK 166783506456973 28 65 exceptions row65 = true := by decide

private def row66 : List ℕ := [0, 2, 11, 2, 232823, 3, 3, 2, 5, 13, 13, 11, 11, 5, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 31, 19]
private theorem valid66 : tableRowOK 166783506456973 28 66 exceptions row66 = true := by decide

private def row67 : List ℕ := [0, 37, 2, 3, 2, 2, 2, 31, 2, 2, 2, 2, 2, 2, 2, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid67 : tableRowOK 166783506456973 28 67 exceptions row67 = true := by decide

private def row68 : List ℕ := [0, 3, 2, 19, 2, 2, 2, 11, 2, 2, 2, 2, 2, 2, 2, 191, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private theorem valid68 : tableRowOK 166783506456973 28 68 exceptions row68 = true := by decide

private def row69 : List ℕ := [0, 2, 3, 2, 3, 11, 73, 2, 3, 3, 3, 19, 19, 19, 19, 2, 19, 7, 29, 13, 29, 29, 29, 29, 5, 23, 3, 0]
private theorem valid69 : tableRowOK 166783506456973 28 69 exceptions row69 = true := by decide

theorem count_le : a 166783506456973 ≤ 3 := by
  have hF : 166783506456973 < Nat.fib 70 := by rw [← Nat.fastFib_eq]; decide
  have hC : 166783506456973 < catalan 28 := by rw [← catalanValue_eq]; decide
  have hsize : exceptions.toFinset.card ≤ 3 := by decide
  refine (a_le_exception_card 166783506456973 70 28 exceptions.toFinset hF hC ?_).trans hsize
  intro s hs hS t ht hT
  interval_cases s
  · exact row_covers 166783506456973 28 2 exceptions row2 valid2 (by decide) t ht hT
  · exact row_covers 166783506456973 28 3 exceptions row3 valid3 (by decide) t ht hT
  · exact row_covers 166783506456973 28 4 exceptions row4 valid4 (by decide) t ht hT
  · exact row_covers 166783506456973 28 5 exceptions row5 valid5 (by decide) t ht hT
  · exact row_covers 166783506456973 28 6 exceptions row6 valid6 (by decide) t ht hT
  · exact row_covers 166783506456973 28 7 exceptions row7 valid7 (by decide) t ht hT
  · exact row_covers 166783506456973 28 8 exceptions row8 valid8 (by decide) t ht hT
  · exact row_covers 166783506456973 28 9 exceptions row9 valid9 (by decide) t ht hT
  · exact row_covers 166783506456973 28 10 exceptions row10 valid10 (by decide) t ht hT
  · exact row_covers 166783506456973 28 11 exceptions row11 valid11 (by decide) t ht hT
  · exact row_covers 166783506456973 28 12 exceptions row12 valid12 (by decide) t ht hT
  · exact row_covers 166783506456973 28 13 exceptions row13 valid13 (by decide) t ht hT
  · exact row_covers 166783506456973 28 14 exceptions row14 valid14 (by decide) t ht hT
  · exact row_covers 166783506456973 28 15 exceptions row15 valid15 (by decide) t ht hT
  · exact row_covers 166783506456973 28 16 exceptions row16 valid16 (by decide) t ht hT
  · exact row_covers 166783506456973 28 17 exceptions row17 valid17 (by decide) t ht hT
  · exact row_covers 166783506456973 28 18 exceptions row18 valid18 (by decide) t ht hT
  · exact row_covers 166783506456973 28 19 exceptions row19 valid19 (by decide) t ht hT
  · exact row_covers 166783506456973 28 20 exceptions row20 valid20 (by decide) t ht hT
  · exact row_covers 166783506456973 28 21 exceptions row21 valid21 (by decide) t ht hT
  · exact row_covers 166783506456973 28 22 exceptions row22 valid22 (by decide) t ht hT
  · exact row_covers 166783506456973 28 23 exceptions row23 valid23 (by decide) t ht hT
  · exact row_covers 166783506456973 28 24 exceptions row24 valid24 (by decide) t ht hT
  · exact row_covers 166783506456973 28 25 exceptions row25 valid25 (by decide) t ht hT
  · exact row_covers 166783506456973 28 26 exceptions row26 valid26 (by decide) t ht hT
  · exact row_covers 166783506456973 28 27 exceptions row27 valid27 (by decide) t ht hT
  · exact row_covers 166783506456973 28 28 exceptions row28 valid28 (by decide) t ht hT
  · exact row_covers 166783506456973 28 29 exceptions row29 valid29 (by decide) t ht hT
  · exact row_covers 166783506456973 28 30 exceptions row30 valid30 (by decide) t ht hT
  · exact row_covers 166783506456973 28 31 exceptions row31 valid31 (by decide) t ht hT
  · exact row_covers 166783506456973 28 32 exceptions row32 valid32 (by decide) t ht hT
  · exact row_covers 166783506456973 28 33 exceptions row33 valid33 (by decide) t ht hT
  · exact row_covers 166783506456973 28 34 exceptions row34 valid34 (by decide) t ht hT
  · exact row_covers 166783506456973 28 35 exceptions row35 valid35 (by decide) t ht hT
  · exact row_covers 166783506456973 28 36 exceptions row36 valid36 (by decide) t ht hT
  · exact row_covers 166783506456973 28 37 exceptions row37 valid37 (by decide) t ht hT
  · exact row_covers 166783506456973 28 38 exceptions row38 valid38 (by decide) t ht hT
  · exact row_covers 166783506456973 28 39 exceptions row39 valid39 (by decide) t ht hT
  · exact row_covers 166783506456973 28 40 exceptions row40 valid40 (by decide) t ht hT
  · exact row_covers 166783506456973 28 41 exceptions row41 valid41 (by decide) t ht hT
  · exact row_covers 166783506456973 28 42 exceptions row42 valid42 (by decide) t ht hT
  · exact row_covers 166783506456973 28 43 exceptions row43 valid43 (by decide) t ht hT
  · exact row_covers 166783506456973 28 44 exceptions row44 valid44 (by decide) t ht hT
  · exact row_covers 166783506456973 28 45 exceptions row45 valid45 (by decide) t ht hT
  · exact row_covers 166783506456973 28 46 exceptions row46 valid46 (by decide) t ht hT
  · exact row_covers 166783506456973 28 47 exceptions row47 valid47 (by decide) t ht hT
  · exact row_covers 166783506456973 28 48 exceptions row48 valid48 (by decide) t ht hT
  · exact row_covers 166783506456973 28 49 exceptions row49 valid49 (by decide) t ht hT
  · exact row_covers 166783506456973 28 50 exceptions row50 valid50 (by decide) t ht hT
  · exact row_covers 166783506456973 28 51 exceptions row51 valid51 (by decide) t ht hT
  · exact row_covers 166783506456973 28 52 exceptions row52 valid52 (by decide) t ht hT
  · exact row_covers 166783506456973 28 53 exceptions row53 valid53 (by decide) t ht hT
  · exact row_covers 166783506456973 28 54 exceptions row54 valid54 (by decide) t ht hT
  · exact row_covers 166783506456973 28 55 exceptions row55 valid55 (by decide) t ht hT
  · exact row_covers 166783506456973 28 56 exceptions row56 valid56 (by decide) t ht hT
  · exact row_covers 166783506456973 28 57 exceptions row57 valid57 (by decide) t ht hT
  · exact row_covers 166783506456973 28 58 exceptions row58 valid58 (by decide) t ht hT
  · exact row_covers 166783506456973 28 59 exceptions row59 valid59 (by decide) t ht hT
  · exact row_covers 166783506456973 28 60 exceptions row60 valid60 (by decide) t ht hT
  · exact row_covers 166783506456973 28 61 exceptions row61 valid61 (by decide) t ht hT
  · exact row_covers 166783506456973 28 62 exceptions row62 valid62 (by decide) t ht hT
  · exact row_covers 166783506456973 28 63 exceptions row63 valid63 (by decide) t ht hT
  · exact row_covers 166783506456973 28 64 exceptions row64 valid64 (by decide) t ht hT
  · exact row_covers 166783506456973 28 65 exceptions row65 valid65 (by decide) t ht hT
  · exact row_covers 166783506456973 28 66 exceptions row66 valid66 (by decide) t ht hT
  · exact row_covers 166783506456973 28 67 exceptions row67 valid67 (by decide) t ht hT
  · exact row_covers 166783506456973 28 68 exceptions row68 valid68 (by decide) t ht hT
  · exact row_covers 166783506456973 28 69 exceptions row69 valid69 (by decide) t ht hT

end HouZengUpperN166783506456973
