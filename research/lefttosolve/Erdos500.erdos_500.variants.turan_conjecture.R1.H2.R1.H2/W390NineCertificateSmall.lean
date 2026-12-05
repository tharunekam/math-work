import W390NineCertificateData

/-! Finite certificates for weighted edit inequalities on nine labels. -/
namespace W390NineCertificate

open W390FlipClauses W390CertificateTree

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

private def cert_unit_cost_0 : Cert Face Quartet :=
  (.empty 3)

private theorem pass_unit_cost_0 :
    check (price 1 1 1 1) 897208380 original faces cert_unit_cost_0 (insert 0 ∅) ∅ = true := by
  decide +kernel

private def cert_unit_cost_1 : Cert Face Quartet :=
  (.split 4 (.empty 8) (.split 19 (.split 3 (.split 22 (.pack [(40,68),(50,78)]) (.split 43
    (.pack [(50,78),(88,81)]) (.empty 15))) (.split 18 (.split 13 (.split 21 (.pack [(14,42),(39,67)])
    (.split 26 (.empty 19) (.split 78 (.pack [(85,42),(115,67),(122,76)]) (.empty 50)))) (.split 14
    (.pack [(22,9),(50,78)]) (.split 64 (.split 34 (.empty 56) (.split 35 (.empty 7) (.split 39 (.split 54
    (.empty 26) (.empty 61)) (.empty 71)))) (.empty 36)))) (.split 39 (.split 54 (.split 22
    (.pack [(40,68),(50,78),(83,76)]) (.split 74 (.pack [(81,40),(101,55)]) (.empty 46))) (.empty 61))
    (.empty 11)))) (.split 40 (.split 3 (.pack [(15,22),(85,78),(81,74)]) (.split 18 (.split 22
    (.pack [(40,68),(53,81),(85,78),(81,74),(84,77)]) (.split 74 (.split 13 (.pack [(37,65),(85,78)])
    (.split 14 (.empty 22) (.split 64 (.pack [(71,39),(91,54),(85,78)]) (.empty 36)))) (.empty 46)))
    (.split 39 (.split 54 (.split 42 (.empty 64) (.split 78 (.split 45 (.empty 17) (.split 76 (.split 65
    (.empty 82) (.split 67 (.pack [(84,77),(116,79)]) (.empty 115))) (.empty 83))) (.empty 85))) (.empty 61)
    ) (.empty 11)))) (.empty 12))))

private theorem pass_unit_cost_1 :
    check (price 1 1 1 1) 897208380 original faces cert_unit_cost_1 (insert 2 (insert 1 ∅)) (insert 0 ∅) = true := by
  decide +kernel

private def cert_unit_cost_2 : Cert Face Quartet :=
  (.split 13 (.split 15 (.empty 23) (.split 19 (.split 21 (.split 17 (.pack [(10,6),(42,24)]) (.split 67
    (.split 65 (.pack [(72,40),(92,55)]) (.split 72 (.pack [(99,62),(118,81),(46,74)]) (.split 78 (.split 40
    (.split 18 (.split 39 (.empty 11) (.split 74 (.split 16 (.empty 9) (.split 20 (.split 41 (.empty 63)
    (.split 77 (.split 66 (.empty 38) (.split 71 (.empty 51) (.empty 114))) (.empty 84))) (.split 66
    (.split 41 (.empty 13) (.split 77 (.split 25 (.empty 43) (.empty 49)) (.empty 84))) (.empty 38))))
    (.empty 81))) (.split 22 (.pack [(40,68),(53,81)]) (.split 74 (.split 24 (.split 16 (.empty 9)
    (.split 20 (.split 41 (.empty 63) (.split 77 (.pack [(114,66),(51,79),(47,75)]) (.empty 84))) (.split 66
    (.split 41 (.empty 13) (.split 77 (.empty 49) (.empty 84))) (.empty 38)))) (.split 76
    (.pack [(83,39),(103,54)]) (.empty 48))) (.empty 46)))) (.split 42 (.split 57 (.split 39 (.empty 38)
    (.split 76 (.split 18 (.pack [(38,20),(124,79)]) (.split 22 (.empty 38) (.split 74 (.split 20 (.split 79
    (.split 75 (.empty 82) (.empty 47)) (.empty 51)) (.split 66 (.split 77 (.empty 49) (.empty 114))
    (.empty 38))) (.empty 46)))) (.empty 83))) (.empty 64)) (.split 47 (.split 18 (.split 74 (.split 20
    (.split 27 (.empty 20) (.split 79 (.empty 86) (.empty 51))) (.split 66 (.split 77 (.empty 49)
    (.empty 114)) (.empty 38))) (.split 76 (.empty 83) (.split 81 (.split 20 (.split 27 (.empty 20)
    (.split 79 (.empty 86) (.empty 51))) (.split 66 (.pack [(114,77),(125,82)]) (.empty 38))) (.empty 122)))
    ) (.split 22 (.empty 40) (.split 74 (.split 24 (.split 20 (.split 79 (.empty 86) (.empty 51)) (.split 66
    (.split 77 (.empty 49) (.empty 114)) (.empty 38))) (.split 76 (.empty 83) (.empty 48))) (.empty 46))))
    (.empty 85)))) (.empty 115)))) (.empty 39))) (.split 26 (.split 17 (.empty 10) (.split 72
    (.pack [(19,47),(99,62)]) (.empty 44))) (.split 78 (.split 40 (.split 65
    (.pack [(92,55),(46,74),(38,20)]) (.split 67 (.pack [(39,17),(46,74),(38,20),(84,77)]) (.split 72
    (.pack [(99,62),(118,81)]) (.empty 115)))) (.split 42 (.pack [(14,6),(64,57)]) (.split 47 (.split 65
    (.empty 72) (.split 67 (.pack [(39,17),(46,74),(38,20)]) (.split 72 (.empty 79) (.empty 115))))
    (.empty 85)))) (.empty 50)))) (.split 65 (.split 34 (.empty 56) (.split 36 (.empty 79) (.split 40
    (.empty 12) (.empty 72)))) (.empty 37)))) (.split 34 (.split 29 (.empty 1) (.split 49 (.split 39
    (.pack [(61,54),(73,66)]) (.split 64 (.split 41 (.pack [(63,56),(111,74),(13,20)]) (.split 66 (.split 74
    (.pack [(46,18),(114,77)]) (.empty 111)) (.empty 73))) (.empty 71))) (.empty 56))) (.empty 6)))

private theorem pass_unit_cost_2 :
    check (price 1 1 1 1) 897208380 original faces cert_unit_cost_2 (insert 1 ∅) (insert 2 (insert 0 ∅)) = true := by
  decide +kernel

private def cert_unit_cost_3 : Cert Face Quartet :=
  .split 2 cert_unit_cost_1 cert_unit_cost_2

private theorem pass_unit_cost_3 :
    check (price 1 1 1 1) 897208380 original faces cert_unit_cost_3 (insert 1 ∅) (insert 0 ∅) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_unit_cost_1, pass_unit_cost_2⟩

private def cert_unit_cost_4 : Cert Face Quartet :=
  (.split 10 (.empty 23) (.split 19 (.split 9 (.split 22 (.pack [(40,68),(50,78)]) (.split 58
    (.pack [(50,78),(46,74)]) (.empty 30))) (.split 18 (.split 13 (.split 21 (.pack [(29,57),(39,67)])
    (.split 26 (.empty 19) (.split 78 (.pack [(85,42),(115,67),(122,76)]) (.empty 50)))) (.split 14
    (.pack [(7,3),(50,78)]) (.split 64 (.split 34 (.empty 56) (.split 35 (.empty 57) (.split 39
    (.pack [(11,2),(61,54)]) (.empty 71)))) (.empty 36)))) (.split 54 (.split 39 (.split 22
    (.pack [(40,68),(50,78),(83,76)]) (.split 74 (.pack [(81,40),(101,55)]) (.empty 46))) (.empty 61))
    (.empty 26)))) (.split 55 (.split 9 (.split 22 (.empty 40) (.empty 30)) (.split 18 (.split 22 (.split 14
    (.empty 7) (.split 68 (.pack [(36,64),(53,81),(101,74)]) (.empty 40))) (.split 74 (.split 13
    (.pack [(37,65),(38,20),(104,77)]) (.split 14 (.empty 7) (.split 64
    (.pack [(71,39),(91,54),(104,77),(112,75)]) (.empty 36)))) (.empty 46))) (.split 54 (.split 39
    (.split 42 (.empty 14) (.split 45 (.empty 17) (.split 76 (.split 64 (.split 74 (.empty 46) (.empty 111))
    (.split 67 (.pack [(115,78),(104,77),(116,79)]) (.split 70 (.empty 77) (.empty 113)))) (.empty 83))))
    (.empty 61)) (.empty 26)))) (.empty 27))))

private theorem pass_unit_cost_4 :
    check (price 1 1 1 1) 897208380 original faces cert_unit_cost_4 (insert 8 (insert 7 ∅)) (insert 1 (insert 0 ∅)) = true := by
  decide +kernel

private def cert_unit_cost_5 : Cert Face Quartet :=
  (.split 13 (.split 15 (.empty 8) (.split 19 (.split 21 (.split 17 (.pack [(25,12),(42,24)]) (.split 67
    (.split 65 (.pack [(72,40),(92,55)]) (.split 72 (.pack [(99,62),(118,81),(46,74)]) (.split 78 (.split 40
    (.split 18 (.split 39 (.empty 11) (.split 74 (.split 16 (.empty 24) (.split 20 (.split 41 (.empty 63)
    (.split 77 (.split 66 (.empty 38) (.split 71 (.empty 51) (.empty 114))) (.empty 84))) (.split 66
    (.split 41 (.empty 13) (.split 77 (.split 25 (.empty 43) (.empty 49)) (.empty 84))) (.empty 38))))
    (.empty 81))) (.split 22 (.pack [(40,68),(53,81)]) (.split 74 (.split 24 (.split 16 (.empty 24)
    (.split 20 (.split 41 (.empty 63) (.split 77 (.pack [(114,66),(51,79),(47,75)]) (.empty 84))) (.split 66
    (.split 41 (.empty 13) (.split 77 (.empty 49) (.empty 84))) (.empty 38)))) (.split 76
    (.pack [(83,39),(103,54)]) (.empty 48))) (.empty 46)))) (.split 42 (.split 57 (.split 39 (.empty 38)
    (.split 76 (.split 18 (.pack [(38,20),(124,79)]) (.split 22 (.empty 38) (.split 74 (.split 20 (.split 79
    (.split 75 (.empty 82) (.empty 47)) (.empty 51)) (.split 66 (.split 77 (.empty 49) (.empty 114))
    (.empty 38))) (.empty 46)))) (.empty 83))) (.empty 64)) (.split 47 (.split 18 (.split 74 (.split 20
    (.split 27 (.empty 20) (.split 79 (.empty 86) (.empty 51))) (.split 66 (.split 77 (.empty 49)
    (.empty 114)) (.empty 38))) (.split 76 (.empty 83) (.split 81 (.split 20 (.split 27 (.empty 20)
    (.split 79 (.empty 86) (.empty 51))) (.split 66 (.pack [(114,77),(125,82)]) (.empty 38))) (.empty 122)))
    ) (.split 22 (.empty 40) (.split 74 (.split 24 (.split 20 (.split 79 (.empty 86) (.empty 51)) (.split 66
    (.split 77 (.empty 49) (.empty 114)) (.empty 38))) (.split 76 (.empty 83) (.empty 48))) (.empty 46))))
    (.empty 85)))) (.empty 115)))) (.empty 39))) (.split 26 (.split 17 (.empty 25) (.split 72
    (.pack [(19,47),(99,62)]) (.empty 44))) (.split 78 (.split 40 (.split 65
    (.pack [(92,55),(46,74),(38,20)]) (.split 67 (.pack [(39,17),(46,74),(38,20),(84,77)]) (.split 72
    (.pack [(99,62),(118,81)]) (.empty 115)))) (.split 42 (.pack [(14,2),(64,57),(74,67)]) (.split 47
    (.split 65 (.empty 72) (.split 67 (.pack [(39,17),(46,74),(38,20)]) (.split 72 (.empty 79) (.empty 115))
    )) (.empty 85)))) (.empty 50)))) (.split 65 (.split 34 (.empty 6) (.split 36 (.empty 8) (.split 40
    (.pack [(12,2),(92,55)]) (.empty 72)))) (.empty 37)))) (.split 49 (.split 29 (.empty 1) (.split 34
    (.split 39 (.pack [(61,54),(73,66)]) (.split 64 (.split 41 (.pack [(63,56),(111,74),(13,20)]) (.split 66
    (.split 74 (.pack [(46,18),(114,77)]) (.empty 111)) (.empty 73))) (.empty 71))) (.empty 56)))
    (.empty 21)))

private theorem pass_unit_cost_5 :
    check (price 1 1 1 1) 897208380 original faces cert_unit_cost_5 (insert 7 ∅) (insert 8 (insert 1 (insert 0 ∅))) = true := by
  decide +kernel

private def cert_unit_cost_6 : Cert Face Quartet :=
  .split 8 cert_unit_cost_4 cert_unit_cost_5

private theorem pass_unit_cost_6 :
    check (price 1 1 1 1) 897208380 original faces cert_unit_cost_6 (insert 7 ∅) (insert 1 (insert 0 ∅)) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_unit_cost_4, pass_unit_cost_5⟩

private def cert_unit_cost_7 : Cert Face Quartet :=
  (.split 28 (.empty 57) (.empty 0))

private theorem pass_unit_cost_7 :
    check (price 1 1 1 1) 897208380 original faces cert_unit_cost_7 ∅ (insert 7 (insert 1 (insert 0 ∅))) = true := by
  decide +kernel

private def cert_unit_cost_8 : Cert Face Quartet :=
  .split 7 cert_unit_cost_6 cert_unit_cost_7

private theorem pass_unit_cost_8 :
    check (price 1 1 1 1) 897208380 original faces cert_unit_cost_8 ∅ (insert 1 (insert 0 ∅)) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_unit_cost_6, pass_unit_cost_7⟩

private def cert_unit_cost_9 : Cert Face Quartet :=
  .split 1 cert_unit_cost_3 cert_unit_cost_8

private theorem pass_unit_cost_9 :
    check (price 1 1 1 1) 897208380 original faces cert_unit_cost_9 ∅ (insert 0 ∅) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_unit_cost_3, pass_unit_cost_8⟩

private def cert_unit_cost_10 : Cert Face Quartet :=
  .split 0 cert_unit_cost_0 cert_unit_cost_9

private theorem pass_unit_cost_10 :
    check (price 1 1 1 1) 897208380 original faces cert_unit_cost_10 ∅ ∅ = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_unit_cost_0, pass_unit_cost_9⟩

theorem unit_cost (X : Finset Face) (clean : Feasible X) :
    897208380 ≤ weight (price 1 1 1 1) X :=
  lower_of_check _ _ cert_unit_cost_10 pass_unit_cost_10 X clean

private def cert_derivative_at_one_0 : Cert Face Quartet :=
  (.split 4 (.split 5 (.split 11 (.split 1 (.pack [(8,15),(6,13)]) (.split 16 (.split 17 (.empty 39)
    (.split 27 (.split 14 (.empty 7) (.split 23 (.pack [(16,44),(31,59)]) (.split 69
    (.pack [(76,44),(96,59)]) (.empty 41)))) (.split 73 (.pack [(80,48),(100,63)]) (.empty 45)))) (.split 37
    (.split 41 (.empty 63) (.split 66 (.split 7 (.empty 21) (.empty 24)) (.empty 73))) (.empty 9))))
    (.split 32 (.pack [(68,46),(63,41)]) (.empty 4))) (.split 25 (.split 15 (.pack [(44,17),(37,13)])
    (.split 16 (.split 17 (.pack [(39,21),(42,24)]) (.split 27 (.split 6 (.empty 5) (.split 48
    (.pack [(70,63),(90,83),(41,23)]) (.empty 20))) (.split 73 (.pack [(80,48),(100,63),(55,83),(41,23)])
    (.empty 45)))) (.split 71 (.pack [(78,37),(98,52),(120,83),(114,77)]) (.empty 43)))) (.split 46
    (.split 47 (.empty 19) (.split 48 (.split 32 (.empty 63) (.split 63
    (.pack [(84,77),(87,80),(106,79),(109,82)]) (.empty 70))) (.split 83 (.split 61 (.empty 68) (.split 63
    (.pack [(70,32),(120,73)]) (.empty 110))) (.empty 90)))) (.empty 18)))) (.split 10 (.split 12
    (.pack [(5,6),(33,25)]) (.split 26 (.pack [(19,6),(44,17)]) (.split 62 (.empty 69) (.empty 34))))
    (.split 31 (.empty 69) (.empty 3))))

private theorem pass_derivative_at_one_0 :
    check (price 3 2 1 0) 599500980 original faces cert_derivative_at_one_0 (insert 0 ∅) ∅ = true := by
  decide +kernel

private def cert_derivative_at_one_1 : Cert Face Quartet :=
  (.split 1 (.split 2 (.split 4 (.pack [(8,15),(11,18)]) (.split 19 (.split 21 (.split 6 (.empty 19)
    (.split 42 (.empty 64) (.empty 14))) (.split 26 (.pack [(19,6),(44,17)]) (.split 78
    (.pack [(85,42),(115,67),(11,18)]) (.empty 50)))) (.split 40 (.split 42 (.empty 64) (.split 47
    (.empty 11) (.split 78 (.pack [(115,67),(81,74),(84,77)]) (.empty 85)))) (.empty 12)))) (.split 13
    (.split 15 (.split 17 (.pack [(10,6),(42,24)]) (.split 26 (.split 6 (.pack [(43,16),(55,27)])
    (.empty 19)) (.split 72 (.empty 99) (.empty 44)))) (.split 19 (.split 21 (.split 17
    (.pack [(10,6),(42,24)]) (.split 67 (.split 65 (.empty 72) (.split 72 (.empty 99) (.split 78
    (.pack [(85,42),(46,18)]) (.empty 115)))) (.empty 39))) (.split 26 (.pack [(19,6),(44,17)]) (.split 78
    (.pack [(85,42),(115,67),(46,18),(38,20)]) (.empty 50)))) (.split 65 (.pack [(72,34),(92,49),(114,77)])
    (.empty 37)))) (.split 34 (.split 35 (.pack [(75,68),(7,14),(73,66)]) (.split 39 (.split 29 (.empty 1)
    (.split 30 (.empty 2) (.split 54 (.split 28 (.empty 58) (.split 49 (.empty 73) (.empty 56))) (.empty 61)
    ))) (.split 64 (.split 49 (.split 65 (.empty 73) (.split 68 (.empty 73) (.split 74
    (.pack [(46,18),(73,66)]) (.empty 111)))) (.split 50 (.pack [(95,68),(73,66)]) (.split 54 (.empty 61)
    (.empty 91)))) (.empty 71)))) (.empty 6)))) (.split 7 (.split 8 (.split 10 (.pack [(23,15),(34,26)])
    (.split 19 (.split 21 (.split 12 (.split 18 (.empty 36) (.empty 26)) (.split 57 (.empty 64) (.empty 29))
    ) (.split 26 (.pack [(19,6),(44,17)]) (.split 78 (.pack [(85,42),(115,67),(26,18)]) (.empty 50))))
    (.split 55 (.split 54 (.pack [(61,39),(103,76)]) (.split 58 (.empty 26) (.split 74 (.split 9 (.empty 30)
    (.split 18 (.split 13 (.empty 37) (.split 14 (.empty 7) (.split 64 (.empty 71) (.empty 36))))
    (.empty 26))) (.empty 101)))) (.empty 27)))) (.split 13 (.split 15 (.pack [(8,4),(44,17),(43,16)])
    (.split 19 (.split 21 (.split 17 (.pack [(25,12),(42,24)]) (.split 67 (.split 65 (.empty 72) (.split 72
    (.empty 99) (.split 78 (.pack [(85,42),(46,18)]) (.empty 115)))) (.empty 39))) (.split 26
    (.pack [(19,6),(44,17)]) (.split 78 (.pack [(85,42),(115,67),(46,18),(38,20)]) (.empty 50)))) (.split 65
    (.pack [(72,34),(92,49),(114,77)]) (.empty 37)))) (.split 49 (.split 50
    (.pack [(95,68),(22,14),(93,66)]) (.split 54 (.split 29 (.empty 1) (.split 30 (.empty 2) (.split 39
    (.split 28 (.empty 58) (.split 34 (.empty 73) (.empty 56))) (.empty 61)))) (.split 64 (.split 34
    (.split 65 (.empty 73) (.split 68 (.empty 73) (.split 74 (.pack [(46,18),(73,66)]) (.empty 111))))
    (.split 35 (.pack [(75,68),(93,66)]) (.split 39 (.empty 61) (.empty 71)))) (.empty 91)))) (.empty 21))))
    (.split 28 (.split 31 (.empty 3) (.split 36 (.pack [(57,35),(79,72)]) (.split 51
    (.pack [(57,35),(23,15)]) (.empty 58)))) (.empty 0))))

private theorem pass_derivative_at_one_1 :
    check (price 3 2 1 0) 599500980 original faces cert_derivative_at_one_1 ∅ (insert 0 ∅) = true := by
  decide +kernel

private def cert_derivative_at_one_2 : Cert Face Quartet :=
  .split 0 cert_derivative_at_one_0 cert_derivative_at_one_1

private theorem pass_derivative_at_one_2 :
    check (price 3 2 1 0) 599500980 original faces cert_derivative_at_one_2 ∅ ∅ = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_derivative_at_one_0, pass_derivative_at_one_1⟩

theorem derivative_at_one (X : Finset Face) (clean : Feasible X) :
    599500980 ≤ weight (price 3 2 1 0) X :=
  lower_of_check _ _ cert_derivative_at_one_2 pass_derivative_at_one_2 X clean

private def cert_mixed_at_two_0 : Cert Face Quartet :=
  (.split 0 (.split 4 (.split 5 (.pack [(4,11),(9,16)]) (.split 25 (.pack [(43,16),(55,27),(49,20),(52,23)])
    (.split 46 (.pack [(90,83),(84,77),(87,80)]) (.empty 18)))) (.split 10 (.split 26 (.empty 19)
    (.empty 34)) (.empty 3))) (.split 1 (.split 2 (.split 4 (.pack [(8,15),(11,18)]) (.split 19 (.split 21
    (.split 6 (.empty 19) (.split 42 (.pack [(64,57),(74,67)]) (.empty 14))) (.split 26
    (.pack [(19,6),(44,17)]) (.split 78 (.pack [(85,42),(115,67),(11,18),(122,76)]) (.empty 50))))
    (.split 40 (.split 42 (.pack [(64,57),(74,67)]) (.split 47 (.empty 11) (.split 78 (.split 65 (.empty 92)
    (.split 67 (.split 39 (.empty 61) (.split 74 (.empty 11) (.empty 81))) (.split 72 (.empty 99)
    (.empty 115)))) (.empty 85)))) (.empty 12)))) (.split 13 (.split 15 (.pack [(23,10),(44,26)]) (.split 19
    (.split 21 (.split 17 (.pack [(10,6),(42,24)]) (.split 67 (.split 65 (.empty 72) (.split 72 (.empty 99)
    (.split 78 (.pack [(85,42),(46,18),(38,20)]) (.empty 115)))) (.empty 39))) (.split 26
    (.pack [(19,6),(44,17)]) (.split 78 (.split 40 (.pack [(115,67),(81,74),(84,77)]) (.split 42
    (.pack [(14,6),(64,57)]) (.split 47 (.pack [(115,67),(46,18)]) (.empty 85)))) (.empty 50)))) (.split 65
    (.split 34 (.pack [(56,49),(71,64)]) (.split 36 (.empty 79) (.split 40 (.empty 12) (.empty 72))))
    (.empty 37)))) (.split 34 (.split 29 (.empty 1) (.split 49 (.split 35 (.empty 7) (.split 39
    (.pack [(61,54),(83,76)]) (.split 64 (.split 65 (.empty 73) (.split 68 (.empty 73) (.split 74
    (.pack [(46,18),(73,66)]) (.empty 111)))) (.empty 71)))) (.empty 56))) (.empty 6)))) (.split 7 (.split 8
    (.split 10 (.pack [(23,15),(34,26)]) (.split 19 (.split 21 (.split 12 (.split 18 (.empty 36) (.empty 26)
    ) (.split 57 (.pack [(64,42),(94,67)]) (.empty 29))) (.split 26 (.pack [(19,6),(44,17)]) (.split 78
    (.pack [(85,42),(115,67),(26,18),(122,76)]) (.empty 50)))) (.split 55 (.split 54
    (.pack [(61,39),(103,76),(104,77)]) (.split 58 (.empty 30) (.split 74 (.split 9 (.empty 30) (.split 18
    (.split 13 (.empty 37) (.split 14 (.empty 7) (.split 64 (.empty 71) (.empty 36)))) (.empty 26)))
    (.empty 101)))) (.empty 27)))) (.split 13 (.split 15 (.pack [(8,4),(44,26)]) (.split 19 (.split 21
    (.split 17 (.pack [(25,12),(42,24)]) (.split 67 (.split 65 (.empty 72) (.split 72 (.empty 99) (.split 78
    (.pack [(85,42),(46,18),(38,20)]) (.empty 115)))) (.empty 39))) (.split 26 (.pack [(19,6),(44,17)])
    (.split 78 (.split 40 (.pack [(115,67),(81,74),(84,77)]) (.split 42 (.pack [(14,2),(64,57)]) (.split 47
    (.pack [(115,67),(46,18)]) (.empty 85)))) (.empty 50)))) (.split 65 (.split 34 (.pack [(56,49),(6,2)])
    (.split 36 (.empty 8) (.split 40 (.pack [(92,55),(12,2)]) (.empty 72)))) (.empty 37)))) (.split 49
    (.split 29 (.empty 1) (.split 34 (.split 35 (.empty 57) (.split 39 (.pack [(61,54),(83,76)]) (.split 64
    (.split 65 (.empty 73) (.split 68 (.empty 73) (.split 74 (.pack [(46,18),(73,66)]) (.empty 111))))
    (.empty 71)))) (.empty 56))) (.empty 21)))) (.split 28 (.pack [(58,36),(57,35)]) (.empty 0)))))

private theorem pass_mixed_at_two_0 :
    check (price 12 8 5 3) 4013601660 original faces cert_mixed_at_two_0 ∅ ∅ = true := by
  decide +kernel

theorem mixed_at_two (X : Finset Face) (clean : Feasible X) :
    4013601660 ≤ weight (price 12 8 5 3) X :=
  lower_of_check _ _ cert_mixed_at_two_0 pass_mixed_at_two_0 X clean

private def cert_linear_tail_0 : Cert Face Quartet :=
  (.split 0 (.split 4 (.split 5 (.split 11 (.split 1 (.pack [(8,15),(6,13)]) (.split 16 (.split 17
    (.empty 39) (.split 27 (.split 14 (.empty 7) (.split 23 (.pack [(16,44),(31,59)]) (.split 69
    (.pack [(76,44),(96,59)]) (.empty 41)))) (.split 73 (.pack [(80,48),(100,63)]) (.empty 45)))) (.split 37
    (.split 41 (.empty 63) (.split 66 (.pack [(114,77),(76,69)]) (.empty 73))) (.empty 9)))) (.split 32
    (.pack [(68,46),(63,41)]) (.empty 4))) (.split 25 (.split 15 (.pack [(44,17),(37,13)]) (.split 16
    (.split 17 (.pack [(39,21),(42,24)]) (.split 27 (.split 6 (.empty 5) (.split 48
    (.pack [(70,63),(90,83),(86,79)]) (.empty 20))) (.split 73 (.pack [(80,48),(100,63),(55,83),(119,82)])
    (.empty 45)))) (.split 71 (.pack [(78,37),(98,52),(120,73),(114,66)]) (.empty 43)))) (.split 46
    (.split 47 (.empty 19) (.split 48 (.split 32 (.empty 63) (.split 63 (.pack [(84,77),(87,80),(106,79)])
    (.empty 70))) (.split 83 (.pack [(110,63),(120,73),(84,77),(87,80)]) (.empty 90)))) (.empty 18))))
    (.split 10 (.split 12 (.pack [(5,6),(33,25)]) (.split 26 (.pack [(19,6),(44,17)]) (.split 62 (.empty 69)
    (.empty 34)))) (.split 31 (.empty 69) (.empty 3)))) (.split 1 (.split 2 (.split 4
    (.pack [(8,15),(11,18)]) (.split 19 (.split 21 (.split 6 (.empty 19) (.split 42 (.empty 64) (.empty 14))
    ) (.split 26 (.pack [(19,6),(44,17)]) (.split 78 (.pack [(85,42),(115,67)]) (.empty 50)))) (.split 40
    (.split 42 (.empty 64) (.split 47 (.empty 11) (.split 78 (.pack [(115,67),(81,74)]) (.empty 85))))
    (.empty 12)))) (.split 13 (.split 15 (.split 17 (.pack [(10,6),(42,24)]) (.split 26 (.split 6
    (.pack [(43,16),(55,27)]) (.empty 19)) (.split 72 (.empty 99) (.empty 44)))) (.split 19 (.split 21
    (.split 17 (.pack [(10,6),(42,24)]) (.split 67 (.split 65 (.empty 72) (.split 72 (.empty 99) (.split 78
    (.empty 85) (.empty 115)))) (.empty 39))) (.split 26 (.pack [(19,6),(44,17)]) (.split 78
    (.pack [(85,42),(115,67),(122,76)]) (.empty 50)))) (.split 65 (.pack [(72,34),(92,49),(114,66)])
    (.empty 37)))) (.split 34 (.split 35 (.pack [(75,68),(7,14),(73,66)]) (.split 39 (.split 29 (.empty 1)
    (.split 30 (.empty 2) (.split 54 (.split 28 (.empty 58) (.split 49 (.empty 73) (.empty 56))) (.empty 61)
    ))) (.split 64 (.split 49 (.split 65 (.empty 73) (.split 68 (.empty 73) (.split 74
    (.pack [(46,18),(73,66)]) (.empty 111)))) (.split 50 (.pack [(95,68),(73,66)]) (.split 54 (.empty 61)
    (.empty 91)))) (.empty 71)))) (.empty 6)))) (.split 7 (.split 8 (.split 10 (.pack [(23,15),(34,26)])
    (.split 19 (.split 21 (.split 12 (.split 18 (.empty 36) (.empty 26)) (.split 57 (.empty 64) (.empty 29))
    ) (.split 26 (.pack [(19,6),(44,17)]) (.split 78 (.pack [(85,42),(115,67)]) (.empty 50)))) (.split 55
    (.split 54 (.pack [(61,39),(103,76)]) (.split 58 (.empty 26) (.split 74 (.split 9 (.empty 30) (.split 18
    (.pack [(36,64),(104,77)]) (.empty 26))) (.empty 101)))) (.empty 27)))) (.split 13 (.split 15
    (.pack [(8,4),(44,17),(43,16)]) (.split 19 (.split 21 (.split 17 (.pack [(25,12),(42,24)]) (.split 67
    (.split 65 (.empty 72) (.split 72 (.empty 99) (.split 78 (.empty 85) (.empty 115)))) (.empty 39)))
    (.split 26 (.pack [(19,6),(44,17)]) (.split 78 (.pack [(85,42),(115,67),(122,76)]) (.empty 50))))
    (.split 65 (.pack [(72,34),(92,49),(114,66)]) (.empty 37)))) (.split 49 (.split 50
    (.pack [(95,68),(22,14),(93,66)]) (.split 54 (.split 29 (.empty 1) (.split 30 (.empty 2) (.split 39
    (.split 28 (.empty 58) (.split 34 (.empty 73) (.empty 56))) (.empty 61)))) (.split 64 (.split 34
    (.split 65 (.empty 73) (.split 68 (.empty 73) (.split 74 (.pack [(46,18),(73,66)]) (.empty 111))))
    (.split 35 (.pack [(75,68),(93,66)]) (.split 39 (.empty 61) (.empty 71)))) (.empty 91)))) (.empty 21))))
    (.split 28 (.split 31 (.empty 3) (.split 36 (.pack [(57,35),(79,72)]) (.split 51
    (.pack [(57,35),(23,15)]) (.empty 58)))) (.empty 0)))))

private theorem pass_linear_tail_0 :
    check (price 4 2 1 0) 599500980 original faces cert_linear_tail_0 ∅ ∅ = true := by
  decide +kernel

theorem linear_tail (X : Finset Face) (clean : Feasible X) :
    599500980 ≤ weight (price 4 2 1 0) X :=
  lower_of_check _ _ cert_linear_tail_0 pass_linear_tail_0 X clean

end W390NineCertificate
