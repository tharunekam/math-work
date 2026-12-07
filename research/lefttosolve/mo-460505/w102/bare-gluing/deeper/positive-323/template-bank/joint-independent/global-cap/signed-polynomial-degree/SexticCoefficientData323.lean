import SexticVectorEvaluation323

namespace W102.Sextic323.Interpolant
open W102.TernarySignedDegree W102.BareCubic323

private def digit (n p : Nat) : Nat := (n / p) % 3

private def trit (n p : Nat) : T := ⟨digit n p, Nat.mod_lt _ (by decide)⟩

private def unpack (exponent coefficient : Nat) : VectorMonomial :=
  let v := v7 (trit coefficient 1) (trit coefficient 3) (trit coefficient 9)
    (trit coefficient 27) (trit coefficient 81) (trit coefficient 243) (trit coefficient 729)
  let vertical := digit exponent 1
  let horizontal : List H :=
    List.replicate (digit exponent 3) H.a ++ List.replicate (digit exponent 9) H.b ++
    List.replicate (digit exponent 27) H.c ++ List.replicate (digit exponent 81) H.d ++
    List.replicate (digit exponent 243) H.e ++ List.replicate (digit exponent 729) H.f
  if bound : vertical + horizontal.length ≤ 6 then ⟨v, vertical, horizontal, bound⟩
  else ⟨origin, 0, [], by decide⟩

private def part0 : List VectorMonomial := [
  unpack 1458 810, unpack 972 483, unpack 486 254, unpack 1944 340, unpack 810 810, unpack 324 1978, unpack 1782 1467, unpack 162 810, unpack 648 1996, unpack 756 572]

private def part10 : List VectorMonomial := [
  unpack 270 2173, unpack 1728 1149, unpack 108 1255, unpack 1080 754, unpack 594 1842, unpack 54 32, unpack 540 702, unpack 216 525, unpack 738 1940, unpack 252 1841]

private def part20 : List VectorMonomial := [
  unpack 1710 491, unpack 90 403, unpack 576 1978, unpack 36 1611, unpack 1494 1580, unpack 1008 603, unpack 18 1842, unpack 732 1941, unpack 246 1861, unpack 1704 872]

private def part30 : List VectorMonomial := [
  unpack 84 730, unpack 570 892, unpack 30 1501, unpack 12 1175, unpack 6 1856, unpack 730 250, unpack 244 1822, unpack 1702 746, unpack 1216 211, unpack 82 46]

private def part40 : List VectorMonomial := [
  unpack 1540 1813, unpack 1054 1290, unpack 568 567, unpack 406 1347, unpack 28 284, unpack 1486 1809, unpack 1000 1418, unpack 514 1190, unpack 838 743, unpack 352 705]

private def part50 : List VectorMonomial := [
  unpack 1810 1347, unpack 190 195, unpack 298 23, unpack 136 545, unpack 10 405, unpack 1468 507, unpack 982 722, unpack 496 1633, unpack 334 670, unpack 172 2082]

private def part60 : List VectorMonomial := [
  unpack 766 1646, unpack 280 1028, unpack 64 1136, unpack 4 1485, unpack 1462 1296, unpack 976 788, unpack 490 2081, unpack 328 232, unpack 166 1044, unpack 58 1146]

private def part70 : List VectorMonomial := [
  unpack 22 499, unpack 1460 655, unpack 974 280, unpack 488 2175, unpack 1946 844, unpack 812 1012, unpack 326 481, unpack 1784 2151, unpack 164 1531, unpack 650 1144]

private def part80 : List VectorMonomial := [
  unpack 758 1591, unpack 272 2118, unpack 1730 24, unpack 110 400, unpack 1568 1058, unpack 1082 291, unpack 596 13, unpack 56 644, unpack 542 98, unpack 218 1139]

private def part90 : List VectorMonomial := [
  unpack 740 1079, unpack 254 48, unpack 1712 1770, unpack 92 1462, unpack 578 2048, unpack 38 1290, unpack 1496 1088, unpack 1010 2164, unpack 20 1094, unpack 734 679]

private def part100 : List VectorMonomial := [
  unpack 248 1267, unpack 1706 2130, unpack 86 1044, unpack 572 1048, unpack 32 659, unpack 14 2081, unpack 8 660]

def coefficients : List VectorMonomial :=
  part0 ++ part10 ++ part20 ++ part30 ++ part40 ++ part50 ++ part60 ++ part70 ++ part80 ++ part90 ++ part100

end W102.Sextic323.Interpolant
