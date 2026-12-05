import W390NineCertificateData

/-! Finite certificates for weighted edit inequalities on nine labels. -/
namespace W390NineCertificate

open W390FlipClauses W390CertificateTree

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

private def cert_quadratic_tail_0 : Cert Face Quartet :=
  (.split 2 (.split 20 (.split 8 (.split 19 (.pack [(50,21),(46,18)]) (.split 25 (.split 10 (.split 12
    (.split 21 (.pack [(48,18),(35,27)]) (.split 57 (.empty 35) (.empty 29))) (.split 26 (.empty 47)
    (.empty 34))) (.empty 27)) (.split 77 (.split 10 (.split 12 (.pack [(29,21),(121,75)]) (.empty 34))
    (.empty 27)) (.empty 49)))) (.split 29 (.split 56 (.split 31 (.split 10 (.split 33 (.split 13 (.split 12
    (.split 27 (.pack [(102,75),(49,25),(54,23)]) (.split 63 (.pack [(109,59),(49,25)]) (.empty 35)))
    (.split 26 (.empty 47) (.empty 34))) (.split 49 (.pack [(37,19),(102,75)]) (.empty 21))) (.empty 69))
    (.empty 3)) (.empty 62)) (.empty 28)) (.empty 1))) (.split 41 (.split 8 (.split 56 (.split 17 (.split 6
    (.pack [(14,21),(82,75)]) (.split 38 (.split 36 (.split 12 (.pack [(29,21),(82,75)]) (.split 53
    (.split 10 (.empty 34) (.split 19 (.empty 46) (.empty 27))) (.empty 25))) (.empty 79)) (.empty 10)))
    (.empty 44)) (.empty 28)) (.split 29 (.split 31 (.split 10 (.split 33 (.split 13 (.split 12 (.split 27
    (.pack [(51,79),(82,75),(54,23)]) (.split 63 (.pack [(106,56),(109,59)]) (.empty 35))) (.split 26
    (.pack [(82,75),(55,27)]) (.empty 34))) (.split 49 (.split 19 (.empty 27) (.split 65
    (.pack [(82,75),(114,66)]) (.empty 37))) (.empty 21))) (.empty 69)) (.empty 3)) (.empty 62)) (.empty 1))
    ) (.empty 13))) (.split 13 (.split 16 (.split 14 (.split 22 (.pack [(53,24),(36,18)]) (.split 68
    (.pack [(111,64),(117,69)]) (.empty 40))) (.split 23 (.split 3 (.split 18 (.split 19 (.empty 12)
    (.split 22 (.empty 53) (.empty 46))) (.split 39 (.empty 83) (.empty 11))) (.split 44 (.split 9
    (.split 30 (.split 31 (.split 10 (.split 33 (.split 12 (.pack [(32,24),(82,75),(52,25)]) (.split 26
    (.empty 47) (.empty 34))) (.empty 69)) (.empty 3)) (.empty 65)) (.empty 2)) (.split 59
    (.pack [(82,75),(52,25)]) (.empty 31))) (.empty 16))) (.split 69 (.split 68 (.empty 40) (.split 71
    (.split 73 (.split 17 (.pack [(42,24),(112,66)]) (.empty 44)) (.split 83 (.empty 110) (.empty 120)))
    (.split 80 (.split 17 (.pack [(42,24),(121,75)]) (.empty 44)) (.empty 117)))) (.empty 41)))) (.split 20
    (.split 41 (.split 25 (.pack [(82,75),(55,27),(52,23)]) (.split 71 (.empty 49) (.empty 43))) (.empty 13)
    ) (.split 66 (.split 25 (.pack [(49,77),(55,27),(52,23)]) (.split 71 (.split 73
    (.pack [(116,79),(119,69)]) (.split 83 (.empty 110) (.empty 120))) (.empty 43))) (.empty 38))))
    (.split 34 (.split 19 (.empty 12) (.split 65 (.split 17 (.split 21 (.empty 48) (.split 67 (.empty 114)
    (.empty 39))) (.empty 44)) (.empty 37))) (.empty 6))))

private theorem pass_quadratic_tail_0 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_0 (insert 15 (insert 7 (insert 1 (insert 11 (insert 5 (insert 4 (insert 0 ∅))))))) ∅ = true := by
  decide +kernel

private def cert_quadratic_tail_1 : Cert Face Quartet :=
  (.split 36 (.split 38 (.split 2 (.split 20 (.split 8 (.split 19 (.pack [(50,21),(46,18)]) (.split 25
    (.split 10 (.split 51 (.split 12 (.split 21 (.pack [(48,18),(35,27)]) (.split 57 (.empty 35) (.empty 29)
    )) (.split 26 (.empty 47) (.empty 34))) (.empty 23)) (.empty 27)) (.split 77 (.split 10 (.split 51
    (.split 12 (.pack [(29,21),(121,75)]) (.empty 34)) (.empty 23)) (.empty 27)) (.empty 49)))) (.split 29
    (.split 56 (.split 31 (.split 10 (.split 51 (.split 33 (.split 13 (.pack [(37,19),(102,75)]) (.split 49
    (.pack [(92,65),(102,75)]) (.empty 21))) (.empty 69)) (.empty 23)) (.empty 3)) (.empty 62)) (.empty 28))
    (.empty 1))) (.split 41 (.split 8 (.split 56 (.split 10 (.split 51 (.split 12 (.pack [(29,21),(82,75)])
    (.empty 34)) (.empty 23)) (.split 19 (.empty 46) (.empty 27))) (.empty 28)) (.split 29 (.split 31
    (.split 10 (.split 51 (.split 33 (.split 13 (.split 19 (.empty 27) (.split 65 (.pack [(82,75),(114,66)])
    (.empty 37))) (.split 49 (.split 65 (.pack [(82,75),(114,66)]) (.empty 92)) (.empty 21))) (.empty 69))
    (.empty 23)) (.empty 3)) (.empty 62)) (.empty 1))) (.empty 13))) (.split 13 (.split 19 (.empty 12)
    (.split 65 (.split 35 (.split 3 (.pack [(11,18),(114,66),(16,23)]) (.split 14 (.split 18 (.empty 46)
    (.split 64 (.empty 112) (.empty 36))) (.empty 7))) (.split 70 (.empty 114) (.empty 77))) (.empty 37)))
    (.split 34 (.split 40 (.empty 74) (.split 65 (.pack [(74,67),(114,66)]) (.empty 72))) (.empty 6))))
    (.split 72 (.empty 118) (.empty 79))) (.empty 8))

private theorem pass_quadratic_tail_1 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_1 (insert 7 (insert 1 (insert 11 (insert 5 (insert 4 (insert 0 ∅)))))) (insert 15 ∅) = true := by
  decide +kernel

private def cert_quadratic_tail_2 : Cert Face Quartet :=
  .split 15 cert_quadratic_tail_0 cert_quadratic_tail_1

private theorem pass_quadratic_tail_2 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_2 (insert 7 (insert 1 (insert 11 (insert 5 (insert 4 (insert 0 ∅)))))) ∅ = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_0, pass_quadratic_tail_1⟩

private def cert_quadratic_tail_3 : Cert Face Quartet :=
  (.split 16 (.split 12 (.split 27 (.split 6 (.split 17 (.split 20 (.split 2 (.split 21
    (.pack [(48,18),(49,25)]) (.split 42 (.empty 47) (.empty 14))) (.split 41
    (.pack [(82,75),(49,25),(54,23)]) (.empty 13))) (.split 21 (.split 2 (.split 41
    (.pack [(48,18),(82,75)]) (.empty 13)) (.empty 14)) (.split 79 (.pack [(124,77),(86,41)]) (.empty 51))))
    (.split 53 (.split 26 (.empty 19) (.split 72 (.empty 118) (.empty 44))) (.empty 25))) (.split 33
    (.split 17 (.split 38 (.split 36 (.split 20 (.split 2 (.split 8 (.split 21 (.empty 14) (.split 57
    (.empty 47) (.empty 29))) (.split 29 (.split 56 (.pack [(102,75),(49,25),(54,23)]) (.empty 28))
    (.empty 1))) (.split 41 (.pack [(82,75),(49,25),(54,23)]) (.empty 13))) (.split 21 (.split 8 (.split 56
    (.pack [(48,18),(102,75)]) (.empty 28)) (.empty 29)) (.split 79 (.pack [(124,77),(86,41)]) (.empty 51)))
    ) (.split 72 (.empty 118) (.empty 79))) (.empty 10)) (.split 53 (.split 26 (.split 13 (.split 29
    (.split 30 (.split 31 (.split 50 (.split 51 (.empty 23) (.empty 95)) (.empty 97)) (.empty 62))
    (.empty 61)) (.empty 64)) (.empty 37)) (.split 72 (.empty 118) (.empty 44))) (.empty 25))) (.empty 5)))
    (.split 63 (.split 6 (.pack [(20,48),(106,56),(109,59)]) (.split 33 (.split 17 (.split 38 (.split 36
    (.split 56 (.split 29 (.split 30 (.split 31 (.split 59 (.split 13 (.split 14 (.empty 36) (.empty 42))
    (.empty 37)) (.split 82 (.empty 89) (.empty 109))) (.empty 62)) (.empty 61)) (.empty 64)) (.split 57
    (.empty 103) (.split 79 (.pack [(124,77),(86,41)]) (.empty 106)))) (.split 72 (.empty 106) (.empty 79)))
    (.empty 10)) (.split 53 (.pack [(44,26),(106,56)]) (.empty 25))) (.empty 5))) (.empty 35))) (.split 26
    (.split 13 (.split 25 (.empty 43) (.split 27 (.split 20 (.empty 49) (.split 21 (.empty 48) (.split 79
    (.empty 54) (.empty 51)))) (.split 83 (.empty 110) (.empty 55)))) (.split 19 (.empty 46) (.empty 37)))
    (.empty 34))) (.split 52 (.split 25 (.split 12 (.split 27 (.split 6 (.split 17 (.split 19 (.empty 46)
    (.split 20 (.split 13 (.split 2 (.split 21 (.empty 48) (.empty 14)) (.split 41 (.pack [(82,75),(52,23)])
    (.empty 13))) (.empty 37)) (.split 77 (.empty 51) (.empty 49)))) (.split 53 (.pack [(44,26),(45,73)])
    (.empty 25))) (.split 33 (.split 17 (.split 38 (.split 36 (.split 19 (.empty 46) (.split 20 (.split 13
    (.split 29 (.split 30 (.split 31 (.split 2 (.split 3 (.split 23 (.split 35 (.split 8 (.empty 1)
    (.split 56 (.empty 102) (.empty 28))) (.empty 77)) (.split 44 (.empty 52) (.empty 16))) (.split 18
    (.empty 46) (.empty 11))) (.split 41 (.pack [(82,75),(52,23)]) (.empty 13))) (.empty 62)) (.empty 61))
    (.empty 64)) (.empty 37)) (.split 77 (.empty 51) (.empty 49)))) (.empty 79)) (.empty 10)) (.split 53
    (.pack [(44,26),(45,73)]) (.empty 25))) (.empty 5))) (.split 63 (.pack [(55,83),(106,56)]) (.empty 35)))
    (.split 26 (.pack [(49,20),(52,23)]) (.empty 34))) (.split 71 (.split 12 (.split 27
    (.pack [(120,73),(114,66),(51,20),(54,23)]) (.split 63 (.pack [(106,56),(109,59)]) (.empty 35)))
    (.split 26 (.pack [(120,73),(114,66)]) (.empty 34))) (.empty 43))) (.empty 24)))

private theorem pass_quadratic_tail_3 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_3 (insert 10 (insert 15 (insert 28 (insert 1 (insert 11 (insert 5 (insert 4 (insert 0 ∅)))))))) (insert 7 ∅) = true := by
  decide +kernel

private def cert_quadratic_tail_4 : Cert Face Quartet :=
  (.split 51 (.split 16 (.split 2 (.split 20 (.split 8 (.split 19 (.pack [(50,21),(46,18)]) (.split 55
    (.empty 47) (.empty 27))) (.split 29 (.split 56 (.split 31 (.empty 3) (.empty 62)) (.empty 28))
    (.empty 1))) (.split 41 (.split 8 (.pack [(27,19),(28,56),(82,75)]) (.split 29 (.split 31 (.empty 3)
    (.empty 62)) (.empty 1))) (.empty 13))) (.split 13 (.split 14 (.split 22 (.pack [(53,24),(36,18)])
    (.split 68 (.pack [(111,64),(117,69)]) (.empty 40))) (.split 23 (.split 3 (.split 18 (.split 19
    (.empty 12) (.split 22 (.empty 53) (.empty 46))) (.split 39 (.empty 83) (.empty 11))) (.split 44
    (.split 9 (.pack [(30,22),(82,75)]) (.split 59 (.pack [(82,75),(52,25)]) (.empty 31))) (.empty 16)))
    (.split 69 (.split 68 (.empty 40) (.split 71 (.split 73 (.split 17 (.pack [(42,24),(112,66)])
    (.empty 44)) (.split 83 (.empty 110) (.empty 120))) (.split 80 (.split 17 (.pack [(42,24),(121,75)])
    (.empty 44)) (.empty 117)))) (.empty 41)))) (.split 34 (.split 19 (.empty 12) (.split 65 (.split 17
    (.split 21 (.empty 48) (.split 67 (.empty 114) (.empty 39))) (.empty 44)) (.empty 37))) (.empty 6))))
    (.split 52 (.split 61 (.pack [(104,56),(107,59),(33,25)]) (.split 71 (.split 72 (.empty 114) (.split 73
    (.split 17 (.split 6 (.split 27 (.pack [(114,66),(119,69),(51,20)]) (.split 48 (.empty 86) (.empty 20)))
    (.split 38 (.split 36 (.split 35 (.split 3 (.split 23 (.pack [(52,25),(114,66),(119,69)]) (.split 44
    (.pack [(82,75),(114,66)]) (.empty 16))) (.split 14 (.pack [(40,22),(114,66)]) (.empty 7))) (.split 70
    (.empty 114) (.empty 77))) (.empty 79)) (.empty 10))) (.split 26 (.empty 45) (.empty 44))) (.split 83
    (.empty 110) (.empty 120)))) (.empty 98))) (.empty 24))) (.empty 23))

private theorem pass_quadratic_tail_4 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_4 (insert 15 (insert 28 (insert 1 (insert 11 (insert 5 (insert 4 (insert 0 ∅))))))) (insert 10 (insert 7 ∅)) = true := by
  decide +kernel

private def cert_quadratic_tail_5 : Cert Face Quartet :=
  .split 10 cert_quadratic_tail_3 cert_quadratic_tail_4

private theorem pass_quadratic_tail_5 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_5 (insert 15 (insert 28 (insert 1 (insert 11 (insert 5 (insert 4 (insert 0 ∅))))))) (insert 7 ∅) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_3, pass_quadratic_tail_4⟩

private def cert_quadratic_tail_6 : Cert Face Quartet :=
  (.split 36 (.split 16 (.split 38 (.split 2 (.split 20 (.split 8 (.split 19 (.pack [(50,21),(46,18)])
    (.split 25 (.split 10 (.split 12 (.split 21 (.pack [(48,18),(35,27)]) (.split 57 (.empty 35) (.empty 29)
    )) (.split 26 (.empty 47) (.empty 34))) (.empty 27)) (.split 77 (.split 10 (.split 12
    (.pack [(29,21),(121,75)]) (.empty 34)) (.empty 27)) (.empty 49)))) (.split 29 (.split 56 (.split 31
    (.split 10 (.split 33 (.split 12 (.split 27 (.pack [(102,75),(49,25),(54,23)]) (.split 63
    (.pack [(109,59),(49,25)]) (.empty 35))) (.split 26 (.empty 47) (.empty 34))) (.empty 69)) (.empty 3))
    (.empty 62)) (.empty 28)) (.empty 1))) (.split 41 (.split 8 (.split 56 (.split 10 (.split 12
    (.pack [(29,21),(82,75)]) (.empty 34)) (.split 19 (.empty 46) (.empty 27))) (.empty 28)) (.split 29
    (.split 31 (.split 10 (.split 33 (.split 12 (.split 27 (.pack [(51,79),(82,75),(54,23)]) (.split 63
    (.pack [(106,56),(109,59)]) (.empty 35))) (.split 26 (.pack [(82,75),(55,27)]) (.empty 34))) (.empty 69)
    ) (.empty 3)) (.empty 62)) (.empty 1))) (.empty 13))) (.split 13 (.split 19 (.empty 12) (.split 65
    (.split 35 (.split 3 (.pack [(11,18),(114,66),(16,23)]) (.split 14 (.split 18 (.empty 46) (.split 64
    (.empty 112) (.empty 36))) (.empty 7))) (.split 70 (.empty 114) (.empty 77))) (.empty 37))) (.split 34
    (.split 40 (.empty 74) (.split 65 (.pack [(74,67),(114,66)]) (.empty 72))) (.empty 6)))) (.split 72
    (.empty 118) (.empty 79))) (.split 52 (.split 38 (.split 2 (.split 20 (.split 8 (.split 13 (.split 49
    (.split 19 (.pack [(50,21),(46,18)]) (.split 65 (.pack [(49,25),(114,66)]) (.empty 37))) (.empty 21))
    (.split 66 (.split 10 (.split 12 (.pack [(29,21),(114,71),(35,27)]) (.split 26 (.empty 49) (.empty 34)))
    (.split 19 (.empty 50) (.empty 27))) (.empty 38))) (.split 29 (.split 56 (.split 31 (.split 10
    (.split 33 (.split 12 (.split 27 (.pack [(102,75),(49,25),(54,23)]) (.split 63
    (.pack [(109,59),(49,25)]) (.empty 35))) (.split 26 (.empty 47) (.empty 34))) (.empty 69)) (.empty 3))
    (.empty 62)) (.empty 28)) (.empty 1))) (.split 41 (.split 8 (.split 56 (.split 10 (.split 12
    (.pack [(29,21),(82,75)]) (.empty 34)) (.split 19 (.empty 46) (.empty 27))) (.empty 28)) (.split 29
    (.split 31 (.split 10 (.split 33 (.split 12 (.split 27 (.pack [(51,79),(82,75),(54,23)]) (.split 63
    (.pack [(106,56),(109,59)]) (.empty 35))) (.split 26 (.pack [(82,75),(55,27)]) (.empty 34))) (.empty 69)
    ) (.empty 3)) (.empty 62)) (.empty 1))) (.empty 13))) (.split 13 (.split 19 (.empty 12) (.split 65
    (.split 20 (.pack [(13,41),(49,25)]) (.split 66 (.split 35 (.split 3 (.pack [(11,18),(16,23)])
    (.split 14 (.split 18 (.empty 46) (.empty 36)) (.empty 7))) (.empty 77)) (.empty 38))) (.empty 37)))
    (.split 34 (.split 40 (.empty 74) (.split 65 (.pack [(74,67),(114,66)]) (.empty 72))) (.empty 6))))
    (.split 72 (.empty 118) (.empty 79))) (.empty 24))) (.empty 8))

private theorem pass_quadratic_tail_6 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_6 (insert 28 (insert 1 (insert 11 (insert 5 (insert 4 (insert 0 ∅)))))) (insert 15 (insert 7 ∅)) = true := by
  decide +kernel

private def cert_quadratic_tail_7 : Cert Face Quartet :=
  .split 15 cert_quadratic_tail_5 cert_quadratic_tail_6

private theorem pass_quadratic_tail_7 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_7 (insert 28 (insert 1 (insert 11 (insert 5 (insert 4 (insert 0 ∅)))))) (insert 7 ∅) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_5, pass_quadratic_tail_6⟩

private def cert_quadratic_tail_8 : Cert Face Quartet :=
  (.empty 0)

private theorem pass_quadratic_tail_8 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_8 (insert 1 (insert 11 (insert 5 (insert 4 (insert 0 ∅))))) (insert 28 (insert 7 ∅)) = true := by
  decide +kernel

private def cert_quadratic_tail_9 : Cert Face Quartet :=
  .split 28 cert_quadratic_tail_7 cert_quadratic_tail_8

private theorem pass_quadratic_tail_9 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_9 (insert 1 (insert 11 (insert 5 (insert 4 (insert 0 ∅))))) (insert 7 ∅) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_7, pass_quadratic_tail_8⟩

private def cert_quadratic_tail_10 : Cert Face Quartet :=
  .split 7 cert_quadratic_tail_2 cert_quadratic_tail_9

private theorem pass_quadratic_tail_10 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_10 (insert 1 (insert 11 (insert 5 (insert 4 (insert 0 ∅))))) ∅ = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_2, pass_quadratic_tail_9⟩

private def cert_quadratic_tail_11 : Cert Face Quartet :=
  (.split 23 (.split 9 (.split 22 (.pack [(53,24),(46,18)]) (.split 25 (.split 10 (.split 12 (.split 24
    (.pack [(48,18),(35,27)]) (.split 60 (.empty 35) (.empty 32))) (.split 26 (.empty 47) (.empty 34)))
    (.empty 30)) (.split 80 (.split 10 (.split 12 (.pack [(32,24),(121,75)]) (.empty 34)) (.empty 30))
    (.empty 52)))) (.split 30 (.split 59 (.split 31 (.split 10 (.split 33 (.split 7 (.split 28 (.split 15
    (.pack [(40,22),(102,75)]) (.split 51 (.split 12 (.split 27 (.pack [(102,75),(52,25),(51,20)])
    (.split 63 (.pack [(106,56),(52,25)]) (.empty 35))) (.split 26 (.empty 47) (.empty 34))) (.empty 23)))
    (.empty 0)) (.split 50 (.split 12 (.split 27 (.pack [(102,75),(52,25),(51,20)]) (.split 63
    (.pack [(106,56),(52,25)]) (.empty 35))) (.split 26 (.empty 47) (.empty 34))) (.empty 22))) (.empty 69))
    (.empty 3)) (.empty 65)) (.empty 31)) (.empty 2))) (.split 44 (.split 9 (.split 59 (.split 10 (.split 12
    (.pack [(32,24),(82,75)]) (.empty 34)) (.split 22 (.empty 46) (.empty 30))) (.empty 31)) (.split 30
    (.split 31 (.split 10 (.split 33 (.split 7 (.split 28 (.split 15 (.split 22 (.empty 30) (.split 68
    (.empty 111) (.empty 40))) (.split 51 (.split 12 (.split 27 (.pack [(54,82),(82,75),(51,20)]) (.split 63
    (.pack [(106,56),(109,59)]) (.empty 35))) (.split 26 (.pack [(82,75),(55,27)]) (.empty 34))) (.empty 23)
    )) (.empty 0)) (.split 50 (.split 12 (.split 27 (.pack [(54,82),(82,75),(51,20)]) (.split 63
    (.pack [(106,56),(109,59)]) (.empty 35))) (.split 26 (.pack [(82,75),(55,27)]) (.empty 34))) (.empty 22)
    )) (.empty 69)) (.empty 3)) (.empty 65)) (.empty 2))) (.empty 16)))

private theorem pass_quadratic_tail_11 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_11 (insert 3 (insert 14 (insert 16 (insert 11 (insert 5 (insert 4 (insert 0 ∅))))))) (insert 1 ∅) = true := by
  decide +kernel

private def cert_quadratic_tail_12 : Cert Face Quartet :=
  (.split 28 (.split 8 (.split 20 (.split 2 (.split 18 (.split 19 (.empty 50) (.split 22 (.empty 15)
    (.empty 46))) (.split 39 (.empty 83) (.empty 11))) (.split 29 (.split 41 (.split 31 (.split 10
    (.split 33 (.split 15 (.pack [(40,22),(82,75)]) (.split 51 (.split 12 (.pack [(29,21),(82,75),(49,25)])
    (.split 26 (.empty 47) (.empty 34))) (.empty 23))) (.empty 69)) (.empty 3)) (.empty 62)) (.empty 13))
    (.empty 1))) (.split 56 (.split 2 (.split 41 (.split 36 (.split 38 (.split 18 (.empty 46) (.split 39
    (.empty 83) (.empty 11))) (.empty 79)) (.empty 75)) (.empty 13)) (.split 29 (.split 31 (.split 10
    (.split 33 (.split 15 (.split 22 (.empty 15) (.split 68 (.empty 111) (.empty 40))) (.split 51 (.split 12
    (.split 21 (.pack [(48,18),(102,75)]) (.split 57 (.empty 35) (.empty 29))) (.split 26
    (.pack [(102,75),(55,27)]) (.empty 34))) (.empty 23))) (.empty 69)) (.empty 3)) (.empty 62)) (.empty 1))
    ) (.empty 28))) (.split 13 (.split 18 (.split 36 (.split 38 (.split 6 (.split 27
    (.pack [(46,19),(51,20),(54,23)]) (.split 48 (.pack [(46,19),(90,46)]) (.empty 20))) (.split 17
    (.split 12 (.split 33 (.split 27 (.pack [(46,19),(51,20),(54,23)]) (.split 63 (.pack [(46,19),(106,56)])
    (.empty 35))) (.empty 5)) (.split 53 (.split 33 (.split 19 (.empty 50) (.split 22 (.empty 15) (.split 74
    (.empty 121) (.empty 46)))) (.empty 60)) (.empty 25))) (.empty 10))) (.split 72 (.empty 46) (.empty 79))
    ) (.split 68 (.empty 46) (.empty 75))) (.split 64 (.pack [(111,65),(112,66)]) (.empty 36))) (.split 49
    (.split 17 (.split 21 (.split 12 (.pack [(29,57),(48,18)]) (.split 53 (.split 57 (.empty 48) (.split 67
    (.empty 115) (.empty 94))) (.empty 25))) (.split 67 (.pack [(115,65),(116,66)]) (.empty 39))) (.split 27
    (.split 20 (.split 56 (.pack [(102,75),(49,25),(54,23)]) (.empty 28)) (.split 21 (.split 36 (.split 38
    (.split 6 (.split 2 (.pack [(11,18),(13,41),(54,23)]) (.empty 14)) (.empty 10)) (.empty 79)) (.split 68
    (.empty 48) (.empty 75))) (.split 79 (.pack [(124,77),(86,41)]) (.empty 51)))) (.split 73 (.split 36
    (.split 38 (.split 6 (.split 48 (.pack [(90,46),(86,41)]) (.empty 20)) (.empty 10)) (.split 72
    (.empty 118) (.empty 79))) (.split 68 (.empty 111) (.empty 75))) (.empty 45)))) (.empty 21))))
    (.empty 0))

private theorem pass_quadratic_tail_12 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_12 (insert 7 (insert 35 (insert 14 (insert 16 (insert 11 (insert 5 (insert 4 (insert 0 ∅)))))))) (insert 3 (insert 1 ∅)) = true := by
  decide +kernel

private def cert_quadratic_tail_13 : Cert Face Quartet :=
  (.split 9 (.split 30 (.split 23 (.split 44 (.split 31 (.split 10 (.split 33 (.split 12
    (.pack [(32,24),(82,75),(52,25)]) (.split 26 (.empty 47) (.empty 34))) (.empty 69)) (.empty 3))
    (.empty 65)) (.empty 16)) (.split 59 (.split 31 (.split 10 (.split 33 (.split 12 (.split 24
    (.pack [(48,18),(102,75)]) (.split 60 (.empty 35) (.empty 32))) (.split 26 (.pack [(102,75),(55,27)])
    (.empty 34))) (.empty 69)) (.empty 3)) (.empty 65)) (.empty 31))) (.empty 2)) (.split 50 (.split 17
    (.split 13 (.split 18 (.split 36 (.split 38 (.split 51 (.split 10 (.split 12 (.split 27
    (.pack [(46,19),(51,20),(54,23)]) (.split 63 (.pack [(46,19),(106,56)]) (.empty 35))) (.split 26
    (.empty 46) (.empty 34))) (.split 15 (.empty 8) (.empty 23))) (.split 68 (.empty 46) (.empty 95)))
    (.split 72 (.empty 46) (.empty 79))) (.split 68 (.empty 46) (.empty 75))) (.split 64
    (.pack [(111,65),(112,66)]) (.empty 36))) (.split 21 (.split 36 (.split 38 (.split 51 (.split 10
    (.split 12 (.split 27 (.split 8 (.split 18 (.empty 46) (.split 54 (.empty 28) (.empty 26))) (.empty 29))
    (.split 63 (.pack [(48,18),(106,56)]) (.empty 35))) (.split 26 (.empty 48) (.empty 34))) (.split 15
    (.empty 8) (.empty 23))) (.split 68 (.empty 48) (.empty 95))) (.split 72 (.empty 48) (.empty 79)))
    (.split 68 (.empty 48) (.empty 75))) (.split 67 (.pack [(115,65),(116,66)]) (.empty 39)))) (.split 27
    (.split 20 (.split 2 (.split 18 (.pack [(46,19),(54,23)]) (.split 39 (.empty 49) (.empty 11)))
    (.split 41 (.pack [(82,75),(49,25),(54,23)]) (.empty 13))) (.split 21 (.split 36 (.split 38 (.split 6
    (.split 2 (.pack [(11,18),(13,41),(54,23)]) (.empty 14)) (.empty 10)) (.empty 79)) (.split 68
    (.empty 48) (.empty 75))) (.split 79 (.pack [(124,77),(86,41)]) (.empty 51)))) (.split 73 (.split 36
    (.split 38 (.split 6 (.split 48 (.pack [(90,46),(86,41)]) (.empty 20)) (.empty 10)) (.split 72
    (.empty 118) (.empty 79))) (.split 68 (.empty 111) (.empty 75))) (.empty 45)))) (.empty 22)))

private theorem pass_quadratic_tail_13 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_13 (insert 35 (insert 14 (insert 16 (insert 11 (insert 5 (insert 4 (insert 0 ∅))))))) (insert 7 (insert 3 (insert 1 ∅))) = true := by
  decide +kernel

private def cert_quadratic_tail_14 : Cert Face Quartet :=
  .split 7 cert_quadratic_tail_12 cert_quadratic_tail_13

private theorem pass_quadratic_tail_14 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_14 (insert 35 (insert 14 (insert 16 (insert 11 (insert 5 (insert 4 (insert 0 ∅))))))) (insert 3 (insert 1 ∅)) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_12, pass_quadratic_tail_13⟩

private def cert_quadratic_tail_15 : Cert Face Quartet :=
  (.empty 7)

private theorem pass_quadratic_tail_15 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_15 (insert 14 (insert 16 (insert 11 (insert 5 (insert 4 (insert 0 ∅)))))) (insert 35 (insert 3 (insert 1 ∅))) = true := by
  decide +kernel

private def cert_quadratic_tail_16 : Cert Face Quartet :=
  .split 35 cert_quadratic_tail_14 cert_quadratic_tail_15

private theorem pass_quadratic_tail_16 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_16 (insert 14 (insert 16 (insert 11 (insert 5 (insert 4 (insert 0 ∅)))))) (insert 3 (insert 1 ∅)) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_14, pass_quadratic_tail_15⟩

private def cert_quadratic_tail_17 : Cert Face Quartet :=
  .split 3 cert_quadratic_tail_11 cert_quadratic_tail_16

private theorem pass_quadratic_tail_17 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_17 (insert 14 (insert 16 (insert 11 (insert 5 (insert 4 (insert 0 ∅)))))) (insert 1 ∅) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_11, pass_quadratic_tail_16⟩

private def cert_quadratic_tail_18 : Cert Face Quartet :=
  (.split 23 (.split 3 (.split 35 (.split 9 (.split 7 (.split 28 (.split 22 (.pack [(53,24),(46,18)])
    (.split 25 (.split 10 (.split 15 (.split 71 (.pack [(120,73),(114,66),(55,27)]) (.empty 43)) (.split 51
    (.split 12 (.split 24 (.pack [(48,18),(35,27)]) (.split 60 (.empty 35) (.empty 32))) (.split 26
    (.empty 47) (.empty 34))) (.empty 23))) (.empty 30)) (.split 80 (.split 10 (.split 12
    (.pack [(32,24),(121,75)]) (.empty 34)) (.empty 30)) (.empty 52)))) (.empty 0)) (.split 50 (.split 22
    (.pack [(53,24),(46,18)]) (.split 25 (.split 10 (.split 12 (.split 24 (.pack [(48,18),(35,27)])
    (.split 60 (.empty 35) (.empty 32))) (.split 26 (.empty 47) (.empty 34))) (.empty 30)) (.split 80
    (.split 10 (.split 12 (.pack [(32,24),(121,75)]) (.empty 34)) (.empty 30)) (.empty 52)))) (.empty 22)))
    (.split 30 (.split 59 (.split 31 (.split 10 (.split 33 (.split 12 (.split 27
    (.pack [(102,75),(52,25),(51,20)]) (.split 63 (.pack [(106,56),(52,25)]) (.empty 35))) (.split 26
    (.empty 47) (.empty 34))) (.empty 69)) (.empty 3)) (.empty 65)) (.empty 31)) (.empty 2))) (.empty 7))
    (.split 44 (.split 9 (.split 30 (.split 31 (.split 10 (.split 33 (.split 7 (.split 28 (.split 15
    (.split 12 (.pack [(32,24),(82,75),(52,25)]) (.split 26 (.empty 47) (.empty 34))) (.split 51 (.split 12
    (.pack [(32,24),(82,75),(52,25)]) (.split 26 (.empty 47) (.empty 34))) (.empty 23))) (.empty 0))
    (.split 50 (.split 12 (.pack [(32,24),(82,75),(52,25)]) (.split 26 (.empty 47) (.empty 34))) (.empty 22)
    )) (.empty 69)) (.empty 3)) (.empty 65)) (.empty 2)) (.split 59 (.pack [(82,75),(52,25)]) (.empty 31)))
    (.empty 16))) (.split 69 (.split 68 (.empty 111) (.split 71 (.split 73 (.split 66 (.empty 116)
    (.split 77 (.empty 112) (.empty 114))) (.split 83 (.empty 110) (.empty 120))) (.split 80 (.split 75
    (.pack [(82,41),(102,56)]) (.split 77 (.empty 112) (.empty 121))) (.empty 117)))) (.empty 41)))

private theorem pass_quadratic_tail_18 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_18 (insert 16 (insert 11 (insert 5 (insert 4 (insert 0 ∅))))) (insert 14 (insert 1 ∅)) = true := by
  decide +kernel

private def cert_quadratic_tail_19 : Cert Face Quartet :=
  .split 14 cert_quadratic_tail_17 cert_quadratic_tail_18

private theorem pass_quadratic_tail_19 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_19 (insert 16 (insert 11 (insert 5 (insert 4 (insert 0 ∅))))) (insert 1 ∅) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_17, pass_quadratic_tail_18⟩

private def cert_quadratic_tail_20 : Cert Face Quartet :=
  (.split 20 (.split 2 (.split 13 (.split 34 (.split 19 (.pack [(50,21),(46,18)]) (.split 25 (.split 10
    (.split 15 (.split 12 (.split 21 (.pack [(48,18),(35,27)]) (.split 57 (.empty 35) (.empty 29)))
    (.split 26 (.empty 47) (.empty 34))) (.split 51 (.pack [(37,65),(43,71)]) (.empty 23))) (.empty 27))
    (.split 77 (.split 10 (.split 12 (.pack [(29,21),(121,75)]) (.empty 34)) (.empty 27)) (.empty 49))))
    (.empty 6)) (.split 66 (.split 10 (.split 15 (.pack [(37,19),(43,25),(47,23)]) (.split 51 (.split 12
    (.pack [(29,21),(114,71),(35,27)]) (.split 26 (.empty 49) (.empty 34))) (.empty 23))) (.split 19
    (.empty 50) (.empty 27))) (.empty 38))) (.split 29 (.split 41 (.split 31 (.split 10 (.split 33
    (.split 15 (.split 25 (.pack [(82,75),(55,27),(52,23)]) (.split 71 (.empty 49) (.empty 43))) (.split 51
    (.split 12 (.pack [(29,21),(82,75),(49,25)]) (.split 26 (.empty 47) (.empty 34))) (.empty 23)))
    (.empty 69)) (.empty 3)) (.empty 62)) (.empty 13)) (.empty 1))) (.split 56 (.split 2 (.split 41
    (.split 10 (.split 12 (.pack [(29,21),(82,75)]) (.empty 34)) (.split 19 (.empty 46) (.empty 27)))
    (.empty 13)) (.split 29 (.split 31 (.split 10 (.split 33 (.split 15 (.split 25
    (.pack [(49,77),(102,75)]) (.split 71 (.pack [(102,75),(120,73),(114,66)]) (.empty 43))) (.split 51
    (.split 12 (.split 21 (.pack [(48,18),(102,75)]) (.split 57 (.empty 35) (.empty 29))) (.split 26
    (.pack [(102,75),(55,27)]) (.empty 34))) (.empty 23))) (.empty 69)) (.empty 3)) (.empty 62)) (.empty 1))
    ) (.empty 28)))

private theorem pass_quadratic_tail_20 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_20 (insert 8 (insert 28 (insert 7 (insert 37 (insert 11 (insert 5 (insert 4 (insert 0 ∅)))))))) (insert 16 (insert 1 ∅)) = true := by
  decide +kernel

private def cert_quadratic_tail_21 : Cert Face Quartet :=
  (.split 13 (.split 20 (.split 56 (.split 2 (.split 29 (.split 34 (.split 31 (.split 10 (.split 33
    (.split 15 (.split 25 (.pack [(102,75),(55,27),(52,23)]) (.split 71 (.empty 49) (.empty 43))) (.split 51
    (.pack [(37,19),(102,75)]) (.empty 23))) (.empty 69)) (.empty 3)) (.empty 62)) (.empty 6)) (.empty 1))
    (.split 41 (.pack [(82,75),(49,25)]) (.empty 13))) (.empty 28)) (.split 66 (.split 65 (.split 34
    (.split 41 (.empty 82) (.empty 73)) (.split 36 (.split 71 (.empty 120) (.empty 78)) (.empty 72)))
    (.split 71 (.split 73 (.pack [(116,79),(119,69)]) (.split 83 (.empty 110) (.empty 120))) (.split 77
    (.split 75 (.pack [(82,41),(102,56)]) (.split 80 (.split 15 (.empty 43) (.empty 37)) (.empty 121)))
    (.empty 114)))) (.empty 38))) (.split 49 (.split 30 (.split 31 (.split 10 (.split 33 (.split 15
    (.split 19 (.empty 27) (.split 65 (.split 12 (.split 17 (.pack [(39,21),(43,25)]) (.empty 44))
    (.empty 34)) (.empty 37))) (.split 51 (.split 55 (.empty 101) (.split 65 (.split 12 (.split 29
    (.split 27 (.pack [(114,66),(51,20),(54,23)]) (.split 63 (.empty 106) (.empty 35))) (.empty 61))
    (.empty 34)) (.empty 92))) (.empty 23))) (.empty 69)) (.empty 3)) (.split 36 (.pack [(65,43),(78,71)])
    (.split 51 (.pack [(65,43),(92,65)]) (.empty 58)))) (.split 35 (.split 31 (.split 10 (.split 33
    (.split 45 (.empty 83) (.split 60 (.empty 103) (.empty 67))) (.empty 69)) (.empty 3)) (.split 36
    (.split 46 (.pack [(90,48),(84,41),(87,44)]) (.split 71 (.split 38 (.split 48 (.empty 90) (.split 73
    (.split 6 (.split 27 (.pack [(114,66),(119,69),(51,20)]) (.empty 20)) (.split 17
    (.pack [(39,21),(114,66),(119,69)]) (.empty 10))) (.empty 80))) (.split 72 (.empty 114) (.empty 79)))
    (.empty 78))) (.split 51 (.pack [(75,68),(92,65)]) (.empty 58)))) (.split 50 (.split 44 (.split 9
    (.split 3 (.split 14 (.split 18 (.pack [(46,19),(82,75)]) (.split 54 (.empty 103) (.empty 26)))
    (.empty 7)) (.empty 2)) (.split 14 (.split 3 (.empty 2) (.empty 7)) (.empty 22))) (.split 69 (.split 9
    (.split 3 (.split 23 (.split 14 (.split 18 (.pack [(46,19),(117,71)]) (.split 54 (.empty 52) (.empty 26)
    )) (.empty 7)) (.empty 16)) (.empty 2)) (.split 14 (.split 23 (.split 59 (.pack [(117,71),(102,75)])
    (.empty 31)) (.empty 41)) (.empty 22))) (.empty 76))) (.empty 57)))) (.empty 21)))

private theorem pass_quadratic_tail_21 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_21 (insert 28 (insert 7 (insert 37 (insert 11 (insert 5 (insert 4 (insert 0 ∅))))))) (insert 8 (insert 16 (insert 1 ∅))) = true := by
  decide +kernel

private def cert_quadratic_tail_22 : Cert Face Quartet :=
  .split 8 cert_quadratic_tail_20 cert_quadratic_tail_21

private theorem pass_quadratic_tail_22 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_22 (insert 28 (insert 7 (insert 37 (insert 11 (insert 5 (insert 4 (insert 0 ∅))))))) (insert 16 (insert 1 ∅)) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_20, pass_quadratic_tail_21⟩

private def cert_quadratic_tail_23 : Cert Face Quartet :=
  (.empty 0)

private theorem pass_quadratic_tail_23 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_23 (insert 7 (insert 37 (insert 11 (insert 5 (insert 4 (insert 0 ∅)))))) (insert 28 (insert 16 (insert 1 ∅))) = true := by
  decide +kernel

private def cert_quadratic_tail_24 : Cert Face Quartet :=
  .split 28 cert_quadratic_tail_22 cert_quadratic_tail_23

private theorem pass_quadratic_tail_24 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_24 (insert 7 (insert 37 (insert 11 (insert 5 (insert 4 (insert 0 ∅)))))) (insert 16 (insert 1 ∅)) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_22, pass_quadratic_tail_23⟩

private def cert_quadratic_tail_25 : Cert Face Quartet :=
  (.split 52 (.split 34 (.split 28 (.empty 0) (.split 29 (.split 30 (.split 35 (.split 31 (.split 10
    (.split 33 (.split 12 (.split 27 (.split 17 (.split 20 (.split 2 (.split 13 (.split 8 (.empty 1)
    (.split 56 (.pack [(102,75),(49,25),(54,23)]) (.empty 28))) (.empty 6)) (.split 41
    (.pack [(82,75),(49,25),(73,66)]) (.empty 13))) (.split 21 (.split 8 (.split 56
    (.pack [(48,18),(102,75)]) (.empty 28)) (.empty 29)) (.split 79 (.pack [(124,77),(86,41)]) (.empty 51)))
    ) (.split 53 (.split 73 (.split 36 (.pack [(72,65),(78,71)]) (.split 68 (.empty 51) (.empty 75)))
    (.empty 45)) (.empty 25))) (.split 63 (.split 17 (.split 73 (.pack [(120,71),(106,56)]) (.empty 45))
    (.split 53 (.split 36 (.pack [(72,65),(78,71)]) (.split 68 (.empty 106) (.empty 75))) (.empty 25)))
    (.empty 35))) (.split 26 (.split 36 (.empty 72) (.empty 75)) (.empty 34))) (.empty 69)) (.empty 3))
    (.split 40 (.empty 65) (.split 55 (.empty 65) (.empty 62)))) (.split 50 (.split 39 (.empty 83)
    (.split 64 (.pack [(111,65),(76,69)]) (.empty 71))) (.empty 57))) (.split 39 (.empty 83) (.split 54
    (.empty 103) (.empty 61)))) (.split 49 (.split 35 (.split 30 (.split 39 (.empty 83) (.split 54
    (.empty 103) (.empty 61))) (.split 50 (.split 36 (.split 40 (.empty 78) (.split 65 (.split 38
    (.pack [(74,67),(78,71)]) (.empty 79)) (.empty 72))) (.split 43 (.empty 81) (.split 68
    (.pack [(111,64),(117,69)]) (.empty 75)))) (.empty 57))) (.split 39 (.empty 83) (.split 64
    (.pack [(111,65),(76,69)]) (.empty 71)))) (.empty 56)))) (.split 41 (.split 39 (.empty 83) (.split 44
    (.split 29 (.split 31 (.split 10 (.split 12 (.split 33 (.split 30 (.split 27 (.split 17 (.split 13
    (.split 15 (.pack [(43,25),(38,20)]) (.empty 37)) (.split 21 (.empty 48) (.empty 39))) (.split 53
    (.pack [(45,73),(51,20),(54,23)]) (.empty 25))) (.split 63 (.empty 106) (.empty 35))) (.empty 67))
    (.empty 64)) (.empty 34)) (.empty 3)) (.empty 62)) (.split 32 (.empty 4) (.split 56 (.split 75
    (.empty 121) (.empty 102)) (.empty 63)))) (.split 75 (.pack [(121,77),(102,56)]) (.empty 82))))
    (.split 66 (.split 65 (.split 36 (.split 71 (.empty 120) (.empty 78)) (.empty 72)) (.split 71 (.split 73
    (.pack [(116,79),(119,69)]) (.split 83 (.empty 110) (.empty 120))) (.split 77 (.split 75
    (.pack [(82,44),(102,56)]) (.split 80 (.split 35 (.split 36 (.empty 78) (.empty 75)) (.empty 76))
    (.empty 121))) (.empty 114)))) (.empty 73)))) (.empty 24))

private theorem pass_quadratic_tail_25 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_25 (insert 37 (insert 11 (insert 5 (insert 4 (insert 0 ∅))))) (insert 7 (insert 16 (insert 1 ∅))) = true := by
  decide +kernel

private def cert_quadratic_tail_26 : Cert Face Quartet :=
  .split 7 cert_quadratic_tail_24 cert_quadratic_tail_25

private theorem pass_quadratic_tail_26 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_26 (insert 37 (insert 11 (insert 5 (insert 4 (insert 0 ∅))))) (insert 16 (insert 1 ∅)) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_24, pass_quadratic_tail_25⟩

private def cert_quadratic_tail_27 : Cert Face Quartet :=
  (.empty 9)

private theorem pass_quadratic_tail_27 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_27 (insert 11 (insert 5 (insert 4 (insert 0 ∅)))) (insert 37 (insert 16 (insert 1 ∅))) = true := by
  decide +kernel

private def cert_quadratic_tail_28 : Cert Face Quartet :=
  .split 37 cert_quadratic_tail_26 cert_quadratic_tail_27

private theorem pass_quadratic_tail_28 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_28 (insert 11 (insert 5 (insert 4 (insert 0 ∅)))) (insert 16 (insert 1 ∅)) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_26, pass_quadratic_tail_27⟩

private def cert_quadratic_tail_29 : Cert Face Quartet :=
  .split 16 cert_quadratic_tail_19 cert_quadratic_tail_28

private theorem pass_quadratic_tail_29 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_29 (insert 11 (insert 5 (insert 4 (insert 0 ∅)))) (insert 1 ∅) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_19, pass_quadratic_tail_28⟩

private def cert_quadratic_tail_30 : Cert Face Quartet :=
  .split 1 cert_quadratic_tail_10 cert_quadratic_tail_29

private theorem pass_quadratic_tail_30 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_30 (insert 11 (insert 5 (insert 4 (insert 0 ∅)))) ∅ = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_10, pass_quadratic_tail_29⟩

private def cert_quadratic_tail_31 : Cert Face Quartet :=
  (.split 2 (.split 20 (.split 8 (.split 56 (.split 10 (.split 25 (.pack [(102,75),(55,27),(52,23)])
    (.split 61 (.empty 49) (.empty 33))) (.split 19 (.empty 46) (.empty 27))) (.empty 28)) (.split 29
    (.split 13 (.split 19 (.empty 37) (.split 25 (.split 31 (.split 10 (.split 33 (.split 48 (.empty 90)
    (.split 63 (.pack [(106,56),(109,59)]) (.empty 70))) (.empty 69)) (.empty 3)) (.empty 62)) (.split 77
    (.split 17 (.split 31 (.split 10 (.pack [(33,61),(121,75)]) (.empty 3)) (.empty 62)) (.empty 44))
    (.empty 49)))) (.split 49 (.split 19 (.pack [(50,21),(46,18)]) (.split 65 (.pack [(49,25),(114,66)])
    (.empty 37))) (.empty 21))) (.empty 1))) (.split 41 (.split 8 (.split 10 (.split 25
    (.pack [(49,77),(82,75)]) (.split 61 (.pack [(104,56),(107,59)]) (.empty 33))) (.split 19
    (.pack [(50,21),(46,18)]) (.empty 27))) (.split 29 (.split 31 (.split 10 (.split 33 (.split 48
    (.pack [(90,46),(89,44)]) (.split 63 (.pack [(106,56),(109,59)]) (.empty 70))) (.empty 69)) (.empty 3))
    (.empty 62)) (.empty 1))) (.empty 13))) (.split 13 (.split 16 (.split 52 (.split 14 (.split 22
    (.pack [(53,24),(36,18)]) (.split 68 (.pack [(111,64),(117,69)]) (.empty 40))) (.split 23 (.split 3
    (.split 18 (.split 19 (.empty 12) (.split 22 (.empty 53) (.empty 46))) (.split 39 (.empty 83)
    (.empty 11))) (.split 44 (.split 17 (.pack [(42,24),(82,75),(52,25)]) (.split 26 (.empty 45) (.empty 44)
    )) (.empty 16))) (.split 69 (.split 68 (.empty 40) (.split 71 (.split 73 (.split 17
    (.pack [(42,24),(112,66)]) (.empty 44)) (.split 83 (.empty 110) (.empty 120))) (.split 80 (.split 17
    (.pack [(42,24),(121,75)]) (.empty 44)) (.empty 117)))) (.empty 41)))) (.empty 24)) (.split 20
    (.split 41 (.split 25 (.pack [(82,75),(55,27),(52,23)]) (.split 71 (.empty 49) (.empty 43))) (.empty 13)
    ) (.split 66 (.split 25 (.pack [(49,77),(55,27),(52,23)]) (.split 71 (.split 73
    (.pack [(116,79),(119,69)]) (.split 83 (.empty 110) (.empty 120))) (.empty 43))) (.empty 38))))
    (.split 34 (.split 19 (.empty 12) (.split 65 (.split 17 (.split 21 (.empty 48) (.split 67 (.empty 114)
    (.empty 39))) (.empty 44)) (.empty 37))) (.empty 6))))

private theorem pass_quadratic_tail_31 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_31 (insert 15 (insert 7 (insert 1 (insert 32 (insert 5 (insert 4 (insert 0 ∅))))))) (insert 11 ∅) = true := by
  decide +kernel

private def cert_quadratic_tail_32 : Cert Face Quartet :=
  (.split 36 (.split 38 (.split 2 (.split 20 (.split 8 (.split 56 (.split 10 (.split 51 (.split 25
    (.pack [(102,75),(55,27),(52,23)]) (.split 61 (.empty 49) (.empty 33))) (.empty 23)) (.split 19
    (.empty 46) (.empty 27))) (.empty 28)) (.split 29 (.split 13 (.split 19 (.pack [(50,21),(46,18)])
    (.split 65 (.pack [(49,25),(114,66)]) (.empty 37))) (.split 49 (.split 16 (.split 52 (.split 19
    (.pack [(50,21),(46,18)]) (.split 25 (.split 31 (.split 10 (.split 51 (.pack [(92,65),(98,71)])
    (.empty 23)) (.empty 3)) (.empty 62)) (.split 77 (.split 31 (.split 10 (.pack [(33,61),(121,75)])
    (.empty 3)) (.empty 62)) (.empty 49)))) (.empty 24)) (.split 66 (.split 31 (.split 10 (.split 51
    (.pack [(92,65),(33,25)]) (.empty 23)) (.empty 3)) (.empty 62)) (.empty 38))) (.empty 21))) (.empty 1)))
    (.split 41 (.split 8 (.split 10 (.split 51 (.split 25 (.pack [(49,77),(82,75)]) (.split 61
    (.pack [(104,56),(107,59)]) (.empty 33))) (.empty 23)) (.split 19 (.pack [(50,21),(46,18)]) (.empty 27))
    ) (.split 29 (.split 31 (.split 10 (.split 51 (.split 33 (.split 48 (.pack [(90,46),(89,44)]) (.split 63
    (.pack [(106,56),(109,59)]) (.empty 70))) (.empty 69)) (.empty 23)) (.empty 3)) (.empty 62)) (.empty 1))
    ) (.empty 13))) (.split 13 (.split 19 (.empty 12) (.split 65 (.split 35 (.split 3
    (.pack [(11,18),(114,66),(16,23)]) (.split 14 (.split 18 (.empty 46) (.split 64 (.empty 112) (.empty 36)
    )) (.empty 7))) (.split 70 (.empty 114) (.empty 77))) (.empty 37))) (.split 34 (.split 40 (.empty 74)
    (.split 65 (.pack [(74,67),(114,66)]) (.empty 72))) (.empty 6)))) (.split 72 (.empty 118) (.empty 79)))
    (.empty 8))

private theorem pass_quadratic_tail_32 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_32 (insert 7 (insert 1 (insert 32 (insert 5 (insert 4 (insert 0 ∅)))))) (insert 15 (insert 11 ∅)) = true := by
  decide +kernel

private def cert_quadratic_tail_33 : Cert Face Quartet :=
  .split 15 cert_quadratic_tail_31 cert_quadratic_tail_32

private theorem pass_quadratic_tail_33 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_33 (insert 7 (insert 1 (insert 32 (insert 5 (insert 4 (insert 0 ∅)))))) (insert 11 ∅) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_31, pass_quadratic_tail_32⟩

private def cert_quadratic_tail_34 : Cert Face Quartet :=
  (.split 10 (.split 25 (.split 12 (.split 6 (.split 27 (.split 17 (.split 37 (.split 16 (.split 71
    (.pack [(120,73),(114,66),(49,20)]) (.empty 43)) (.empty 9)) (.split 52 (.split 16 (.split 71
    (.pack [(120,73),(114,66),(49,20)]) (.empty 43)) (.empty 24)) (.empty 59))) (.split 53
    (.pack [(44,26),(49,20)]) (.empty 25))) (.split 48 (.pack [(55,83),(86,41)]) (.empty 20))) (.split 33
    (.split 48 (.pack [(90,46),(86,41)]) (.split 63 (.pack [(106,56),(109,59)]) (.empty 70))) (.empty 5)))
    (.split 26 (.pack [(49,20),(52,23)]) (.empty 34))) (.split 61 (.split 56 (.split 59 (.split 8 (.split 9
    (.split 12 (.empty 29) (.empty 34)) (.empty 26)) (.empty 28)) (.empty 107)) (.split 77 (.empty 107)
    (.empty 104))) (.empty 33))) (.split 51 (.split 37 (.split 16 (.split 2 (.split 20 (.split 8 (.split 56
    (.pack [(27,19),(102,75)]) (.empty 28)) (.split 29 (.split 34 (.split 19 (.pack [(50,21),(46,18)])
    (.split 25 (.split 71 (.pack [(120,73),(114,66),(55,27)]) (.empty 43)) (.split 77 (.split 13 (.empty 6)
    (.empty 37)) (.empty 49)))) (.split 49 (.pack [(92,65),(49,25),(73,66)]) (.empty 56))) (.empty 1)))
    (.split 41 (.split 8 (.split 19 (.pack [(50,21),(46,18)]) (.empty 27)) (.split 29 (.split 31 (.empty 3)
    (.empty 62)) (.empty 1))) (.empty 13))) (.split 13 (.split 14 (.split 22 (.pack [(53,24),(36,18)])
    (.split 68 (.pack [(111,64),(117,69)]) (.empty 40))) (.split 23 (.split 3 (.split 18 (.split 19
    (.empty 12) (.split 22 (.empty 53) (.empty 46))) (.split 39 (.empty 83) (.empty 11))) (.split 44
    (.split 17 (.pack [(42,24),(82,75),(52,25)]) (.split 26 (.empty 45) (.empty 44))) (.empty 16)))
    (.split 69 (.split 68 (.empty 40) (.split 71 (.split 73 (.split 17 (.pack [(42,24),(112,66)])
    (.empty 44)) (.split 83 (.empty 110) (.empty 120))) (.split 80 (.split 17 (.pack [(42,24),(121,75)])
    (.empty 44)) (.empty 117)))) (.empty 41)))) (.split 34 (.split 19 (.empty 12) (.split 65 (.split 17
    (.split 21 (.empty 48) (.split 67 (.empty 114) (.empty 39))) (.empty 44)) (.empty 37))) (.empty 6))))
    (.empty 9)) (.split 52 (.split 16 (.split 61 (.split 56 (.split 59 (.split 8 (.empty 27) (.empty 28))
    (.empty 107)) (.split 77 (.empty 107) (.empty 104))) (.split 71 (.split 31 (.empty 3) (.split 46
    (.pack [(90,48),(84,41)]) (.empty 68))) (.empty 98))) (.empty 24)) (.empty 59))) (.empty 23)))

private theorem pass_quadratic_tail_34 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_34 (insert 15 (insert 28 (insert 1 (insert 32 (insert 5 (insert 4 (insert 0 ∅))))))) (insert 7 (insert 11 ∅)) = true := by
  decide +kernel

private def cert_quadratic_tail_35 : Cert Face Quartet :=
  (.split 36 (.split 37 (.split 16 (.split 46 (.pack [(90,48),(84,41),(87,44)]) (.split 71 (.split 25
    (.split 38 (.pack [(80,73),(114,66),(55,27),(52,23)]) (.empty 79)) (.empty 43)) (.empty 78))) (.empty 9)
    ) (.split 52 (.split 16 (.split 38 (.split 2 (.split 20 (.split 8 (.split 56 (.split 10 (.split 25
    (.pack [(102,75),(55,27),(52,23)]) (.split 61 (.empty 49) (.empty 33))) (.split 19 (.empty 46)
    (.empty 27))) (.empty 28)) (.split 29 (.split 34 (.pack [(72,65),(74,67)]) (.split 49 (.split 19
    (.pack [(50,21),(46,18)]) (.split 25 (.split 31 (.split 10 (.split 33 (.split 48 (.empty 90) (.split 63
    (.pack [(106,56),(109,59)]) (.empty 70))) (.empty 69)) (.empty 3)) (.empty 62)) (.split 77 (.split 31
    (.split 10 (.pack [(33,61),(121,75)]) (.empty 3)) (.empty 62)) (.empty 49)))) (.empty 56))) (.empty 1)))
    (.split 41 (.split 8 (.split 10 (.split 25 (.pack [(49,77),(82,75)]) (.split 61
    (.pack [(104,56),(107,59)]) (.empty 33))) (.split 19 (.pack [(50,21),(46,18)]) (.empty 27))) (.split 29
    (.split 31 (.split 10 (.split 33 (.split 48 (.pack [(90,46),(89,44)]) (.split 63
    (.pack [(106,56),(109,59)]) (.empty 70))) (.empty 69)) (.empty 3)) (.empty 62)) (.empty 1))) (.empty 13)
    )) (.split 13 (.split 19 (.empty 12) (.split 65 (.split 35 (.split 3 (.pack [(11,18),(114,66),(16,23)])
    (.split 14 (.split 18 (.empty 46) (.split 64 (.empty 112) (.empty 36))) (.empty 7))) (.split 70
    (.empty 114) (.empty 77))) (.empty 37))) (.split 34 (.pack [(72,65),(74,67),(73,66)]) (.empty 6))))
    (.split 72 (.empty 118) (.empty 79))) (.empty 24)) (.empty 59))) (.empty 8))

private theorem pass_quadratic_tail_35 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_35 (insert 28 (insert 1 (insert 32 (insert 5 (insert 4 (insert 0 ∅)))))) (insert 15 (insert 7 (insert 11 ∅))) = true := by
  decide +kernel

private def cert_quadratic_tail_36 : Cert Face Quartet :=
  .split 15 cert_quadratic_tail_34 cert_quadratic_tail_35

private theorem pass_quadratic_tail_36 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_36 (insert 28 (insert 1 (insert 32 (insert 5 (insert 4 (insert 0 ∅)))))) (insert 7 (insert 11 ∅)) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_34, pass_quadratic_tail_35⟩

private def cert_quadratic_tail_37 : Cert Face Quartet :=
  (.empty 0)

private theorem pass_quadratic_tail_37 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_37 (insert 1 (insert 32 (insert 5 (insert 4 (insert 0 ∅))))) (insert 28 (insert 7 (insert 11 ∅))) = true := by
  decide +kernel

private def cert_quadratic_tail_38 : Cert Face Quartet :=
  .split 28 cert_quadratic_tail_36 cert_quadratic_tail_37

private theorem pass_quadratic_tail_38 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_38 (insert 1 (insert 32 (insert 5 (insert 4 (insert 0 ∅))))) (insert 7 (insert 11 ∅)) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_36, pass_quadratic_tail_37⟩

private def cert_quadratic_tail_39 : Cert Face Quartet :=
  .split 7 cert_quadratic_tail_33 cert_quadratic_tail_38

private theorem pass_quadratic_tail_39 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_39 (insert 1 (insert 32 (insert 5 (insert 4 (insert 0 ∅))))) (insert 11 ∅) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_33, pass_quadratic_tail_38⟩

private def cert_quadratic_tail_40 : Cert Face Quartet :=
  (.split 23 (.split 9 (.split 59 (.split 10 (.split 25 (.pack [(102,75),(55,27),(49,20)]) (.split 61
    (.empty 52) (.empty 33))) (.split 22 (.empty 46) (.empty 30))) (.empty 31)) (.split 30 (.split 7
    (.split 28 (.split 52 (.split 22 (.pack [(53,24),(46,18)]) (.split 25 (.split 31 (.split 10 (.split 33
    (.split 48 (.empty 90) (.split 63 (.pack [(106,56),(109,59)]) (.empty 70))) (.empty 69)) (.empty 3))
    (.empty 65)) (.split 80 (.split 31 (.split 10 (.pack [(33,61),(121,75)]) (.empty 3)) (.empty 65))
    (.empty 52)))) (.empty 24)) (.empty 0)) (.split 50 (.split 22 (.pack [(53,24),(46,18)]) (.split 25
    (.split 31 (.split 10 (.split 33 (.split 48 (.empty 90) (.split 63 (.pack [(106,56),(109,59)])
    (.empty 70))) (.empty 69)) (.empty 3)) (.empty 65)) (.split 80 (.split 31 (.split 10
    (.pack [(33,61),(121,75)]) (.empty 3)) (.empty 65)) (.empty 52)))) (.empty 22))) (.empty 2))) (.split 44
    (.split 9 (.split 10 (.split 25 (.pack [(52,80),(82,75)]) (.split 61 (.pack [(104,56),(107,59)])
    (.empty 33))) (.split 22 (.pack [(53,24),(46,18)]) (.empty 30))) (.split 30 (.split 31 (.split 10
    (.split 33 (.split 48 (.pack [(90,46),(86,41)]) (.split 63 (.pack [(106,56),(109,59)]) (.empty 70)))
    (.empty 69)) (.empty 3)) (.empty 65)) (.empty 2))) (.empty 16)))

private theorem pass_quadratic_tail_40 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_40 (insert 3 (insert 14 (insert 16 (insert 32 (insert 5 (insert 4 (insert 0 ∅))))))) (insert 1 (insert 11 ∅)) = true := by
  decide +kernel

private def cert_quadratic_tail_41 : Cert Face Quartet :=
  (.split 28 (.split 52 (.split 8 (.split 2 (.split 18 (.split 20 (.pack [(46,19),(28,56)]) (.split 41
    (.pack [(46,19),(82,75)]) (.empty 13))) (.split 39 (.empty 83) (.empty 11))) (.split 29 (.split 34
    (.split 9 (.split 30 (.split 50 (.empty 57) (.empty 22)) (.empty 2)) (.split 18 (.split 31 (.split 10
    (.split 33 (.pack [(46,19),(70,48),(33,25)]) (.empty 69)) (.empty 3)) (.empty 62)) (.split 54
    (.empty 103) (.empty 26)))) (.split 49 (.split 9 (.split 30 (.split 50 (.empty 57) (.empty 22))
    (.empty 2)) (.split 18 (.split 31 (.split 10 (.split 33 (.pack [(46,19),(70,48),(33,25)]) (.empty 69))
    (.empty 3)) (.empty 62)) (.split 54 (.empty 103) (.empty 26)))) (.empty 56))) (.empty 1))) (.split 13
    (.split 18 (.split 36 (.split 38 (.split 6 (.split 27 (.pack [(46,19),(51,20),(54,23)]) (.split 48
    (.pack [(46,19),(90,46)]) (.empty 20))) (.split 17 (.split 12 (.split 33 (.split 48
    (.pack [(46,19),(90,46)]) (.split 63 (.pack [(46,19),(106,56)]) (.empty 70))) (.empty 5)) (.split 53
    (.split 33 (.split 48 (.pack [(46,19),(90,46)]) (.split 63 (.pack [(46,19),(106,56)]) (.empty 70)))
    (.empty 60)) (.empty 25))) (.empty 10))) (.split 72 (.empty 46) (.empty 79))) (.split 68 (.empty 46)
    (.empty 75))) (.split 64 (.pack [(111,65),(112,66)]) (.empty 36))) (.split 49 (.split 17 (.split 21
    (.split 12 (.pack [(29,57),(48,18)]) (.split 53 (.pack [(94,67),(48,18),(100,73)]) (.empty 25)))
    (.split 67 (.pack [(115,65),(116,66)]) (.empty 39))) (.split 27 (.split 12 (.split 6 (.split 38
    (.split 36 (.split 20 (.split 2 (.pack [(14,21),(11,18),(49,25)]) (.split 41
    (.pack [(82,75),(49,25),(54,23)]) (.empty 13))) (.split 21 (.empty 29) (.split 79
    (.pack [(124,77),(86,41)]) (.empty 51)))) (.split 72 (.empty 75) (.empty 79))) (.empty 10)) (.split 33
    (.split 48 (.pack [(90,46),(86,41)]) (.split 63 (.split 29 (.split 31 (.split 10
    (.pack [(106,56),(109,59),(33,25)]) (.empty 3)) (.empty 62)) (.empty 64)) (.empty 70))) (.empty 5)))
    (.split 63 (.split 56 (.pack [(109,59),(93,66)]) (.split 79 (.empty 124) (.empty 106))) (.empty 35)))
    (.split 73 (.split 36 (.split 38 (.split 6 (.split 48 (.pack [(90,46),(86,41)]) (.empty 20)) (.empty 10)
    ) (.split 72 (.empty 118) (.empty 79))) (.split 68 (.empty 111) (.empty 75))) (.empty 45)))) (.empty 21)
    ))) (.empty 24)) (.empty 0))

private theorem pass_quadratic_tail_41 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_41 (insert 7 (insert 35 (insert 14 (insert 16 (insert 32 (insert 5 (insert 4 (insert 0 ∅)))))))) (insert 3 (insert 1 (insert 11 ∅))) = true := by
  decide +kernel

private def cert_quadratic_tail_42 : Cert Face Quartet :=
  (.split 9 (.split 30 (.split 8 (.split 2 (.split 18 (.pack [(26,54),(46,19)]) (.split 39 (.empty 83)
    (.empty 11))) (.split 29 (.split 10 (.split 25 (.split 31 (.split 33 (.split 48
    (.pack [(90,46),(86,41)]) (.split 63 (.pack [(106,56),(109,59)]) (.empty 70))) (.empty 69)) (.empty 62))
    (.split 61 (.split 31 (.split 33 (.pack [(70,48),(104,56),(107,59)]) (.empty 64)) (.empty 62))
    (.empty 33))) (.split 19 (.empty 12) (.split 55 (.empty 30) (.empty 27)))) (.empty 1))) (.split 18
    (.split 31 (.split 10 (.split 33 (.pack [(46,19),(70,48),(33,25)]) (.empty 69)) (.empty 3)) (.empty 65))
    (.split 54 (.empty 103) (.empty 26)))) (.empty 2)) (.split 50 (.split 17 (.split 13 (.split 18
    (.split 36 (.split 38 (.split 51 (.split 10 (.split 25 (.pack [(46,19),(55,27)]) (.split 61 (.empty 46)
    (.empty 33))) (.split 15 (.empty 8) (.empty 23))) (.split 68 (.empty 46) (.empty 95))) (.split 72
    (.empty 46) (.empty 79))) (.split 68 (.empty 46) (.empty 75))) (.split 64 (.pack [(111,65),(112,66)])
    (.empty 36))) (.split 21 (.split 36 (.split 38 (.split 51 (.split 10 (.split 25
    (.pack [(48,18),(55,27),(49,20)]) (.split 61 (.pack [(48,18),(104,56)]) (.empty 33))) (.split 15
    (.empty 8) (.empty 23))) (.split 68 (.empty 48) (.empty 95))) (.split 72 (.empty 48) (.empty 79)))
    (.split 68 (.empty 48) (.empty 75))) (.split 67 (.pack [(115,65),(116,66)]) (.empty 39)))) (.split 27
    (.split 12 (.split 53 (.split 6 (.split 38 (.split 36 (.split 20 (.split 2
    (.pack [(14,21),(11,18),(49,25)]) (.split 41 (.pack [(82,75),(49,25),(54,23)]) (.empty 13))) (.split 21
    (.split 2 (.pack [(11,18),(13,41),(54,23)]) (.empty 14)) (.split 79 (.pack [(124,77),(86,41)])
    (.empty 51)))) (.split 72 (.empty 75) (.empty 79))) (.empty 10)) (.split 33 (.split 48
    (.pack [(90,46),(86,41)]) (.split 63 (.split 29 (.split 31 (.split 10
    (.pack [(106,56),(109,59),(33,25)]) (.empty 3)) (.empty 62)) (.empty 64)) (.empty 70))) (.empty 5)))
    (.empty 25)) (.split 63 (.split 56 (.pack [(109,59),(51,20)]) (.split 79 (.empty 124) (.empty 106)))
    (.empty 35))) (.split 73 (.split 36 (.split 38 (.split 6 (.split 48 (.pack [(90,46),(86,41)])
    (.empty 20)) (.empty 10)) (.split 72 (.empty 118) (.empty 79))) (.split 68 (.empty 111) (.empty 75)))
    (.empty 45)))) (.empty 22)))

private theorem pass_quadratic_tail_42 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_42 (insert 35 (insert 14 (insert 16 (insert 32 (insert 5 (insert 4 (insert 0 ∅))))))) (insert 7 (insert 3 (insert 1 (insert 11 ∅)))) = true := by
  decide +kernel

private def cert_quadratic_tail_43 : Cert Face Quartet :=
  .split 7 cert_quadratic_tail_41 cert_quadratic_tail_42

private theorem pass_quadratic_tail_43 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_43 (insert 35 (insert 14 (insert 16 (insert 32 (insert 5 (insert 4 (insert 0 ∅))))))) (insert 3 (insert 1 (insert 11 ∅))) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_41, pass_quadratic_tail_42⟩

private def cert_quadratic_tail_44 : Cert Face Quartet :=
  (.empty 7)

private theorem pass_quadratic_tail_44 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_44 (insert 14 (insert 16 (insert 32 (insert 5 (insert 4 (insert 0 ∅)))))) (insert 35 (insert 3 (insert 1 (insert 11 ∅)))) = true := by
  decide +kernel

private def cert_quadratic_tail_45 : Cert Face Quartet :=
  .split 35 cert_quadratic_tail_43 cert_quadratic_tail_44

private theorem pass_quadratic_tail_45 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_45 (insert 14 (insert 16 (insert 32 (insert 5 (insert 4 (insert 0 ∅)))))) (insert 3 (insert 1 (insert 11 ∅))) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_43, pass_quadratic_tail_44⟩

private def cert_quadratic_tail_46 : Cert Face Quartet :=
  .split 3 cert_quadratic_tail_40 cert_quadratic_tail_45

private theorem pass_quadratic_tail_46 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_46 (insert 14 (insert 16 (insert 32 (insert 5 (insert 4 (insert 0 ∅)))))) (insert 1 (insert 11 ∅)) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_40, pass_quadratic_tail_45⟩

private def cert_quadratic_tail_47 : Cert Face Quartet :=
  (.split 23 (.split 3 (.split 35 (.split 9 (.split 59 (.split 7 (.split 28 (.split 52 (.split 10 (.split 25
    (.pack [(102,75),(55,27),(49,20)]) (.split 61 (.empty 52) (.empty 33))) (.split 22 (.empty 46)
    (.empty 30))) (.empty 24)) (.empty 0)) (.split 50 (.split 10 (.split 25
    (.pack [(102,75),(55,27),(49,20)]) (.split 61 (.empty 52) (.empty 33))) (.split 22 (.empty 46)
    (.empty 30))) (.empty 22))) (.empty 31)) (.split 30 (.split 22 (.pack [(53,24),(46,18)]) (.split 25
    (.split 31 (.split 10 (.split 33 (.split 48 (.empty 90) (.split 63 (.pack [(106,56),(109,59)])
    (.empty 70))) (.empty 69)) (.empty 3)) (.empty 65)) (.split 80 (.split 31 (.split 10
    (.pack [(33,61),(121,75)]) (.empty 3)) (.empty 65)) (.empty 52)))) (.empty 2))) (.empty 7)) (.split 44
    (.split 39 (.empty 47) (.split 41 (.split 31 (.split 10 (.split 25 (.empty 55) (.empty 33)) (.empty 3))
    (.empty 68)) (.split 75 (.pack [(121,77),(102,56)]) (.empty 82)))) (.empty 16))) (.split 69 (.split 68
    (.empty 111) (.split 71 (.split 73 (.split 31 (.split 10 (.split 25 (.empty 52) (.empty 33)) (.empty 3))
    (.empty 68)) (.split 83 (.empty 110) (.empty 120))) (.split 80 (.split 75 (.pack [(82,41),(102,56)])
    (.split 77 (.empty 112) (.empty 121))) (.empty 117)))) (.empty 41)))

private theorem pass_quadratic_tail_47 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_47 (insert 16 (insert 32 (insert 5 (insert 4 (insert 0 ∅))))) (insert 14 (insert 1 (insert 11 ∅))) = true := by
  decide +kernel

private def cert_quadratic_tail_48 : Cert Face Quartet :=
  .split 14 cert_quadratic_tail_46 cert_quadratic_tail_47

private theorem pass_quadratic_tail_48 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_48 (insert 16 (insert 32 (insert 5 (insert 4 (insert 0 ∅))))) (insert 1 (insert 11 ∅)) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_46, pass_quadratic_tail_47⟩

private def cert_quadratic_tail_49 : Cert Face Quartet :=
  (.split 37 (.split 29 (.split 30 (.split 28 (.split 7 (.split 34 (.split 8 (.split 9 (.split 10 (.split 25
    (.split 31 (.split 33 (.split 48 (.pack [(90,46),(86,41)]) (.split 63 (.pack [(106,56),(109,59)])
    (.empty 70))) (.empty 69)) (.empty 62)) (.split 61 (.split 31 (.split 33
    (.pack [(70,48),(104,56),(107,59)]) (.empty 64)) (.empty 62)) (.empty 33))) (.split 19
    (.pack [(30,22),(50,21)]) (.split 55 (.empty 30) (.empty 27)))) (.split 18 (.split 31 (.split 10
    (.split 33 (.pack [(46,19),(70,48),(33,25)]) (.empty 69)) (.empty 3)) (.empty 62)) (.split 54
    (.empty 103) (.empty 26)))) (.split 13 (.split 2 (.split 20 (.split 19 (.pack [(50,21),(46,18)])
    (.split 25 (.split 31 (.split 10 (.split 33 (.split 48 (.empty 90) (.split 63
    (.pack [(106,56),(109,59)]) (.empty 70))) (.empty 69)) (.empty 3)) (.empty 62)) (.split 77 (.split 15
    (.split 71 (.pack [(121,75),(120,73)]) (.empty 43)) (.empty 37)) (.empty 49)))) (.split 41 (.split 66
    (.split 31 (.split 10 (.pack [(114,71),(82,75),(33,25)]) (.empty 3)) (.empty 62)) (.empty 38))
    (.empty 13))) (.empty 6)) (.split 49 (.split 31 (.split 10 (.split 33 (.split 48
    (.pack [(90,46),(86,41),(89,44)]) (.split 63 (.pack [(106,56),(109,59),(33,25)]) (.empty 70)))
    (.empty 69)) (.empty 3)) (.split 36 (.pack [(62,40),(65,43)]) (.split 51 (.pack [(62,40),(65,43)])
    (.empty 58)))) (.empty 21)))) (.split 49 (.split 41 (.split 31 (.split 10 (.split 33 (.split 48
    (.pack [(90,46),(89,44)]) (.split 63 (.pack [(106,56),(109,59)]) (.empty 70))) (.empty 69)) (.empty 3))
    (.empty 62)) (.split 66 (.split 65 (.split 31 (.split 10 (.split 25 (.empty 49) (.empty 33)) (.empty 3))
    (.empty 62)) (.split 71 (.split 31 (.split 10 (.split 33 (.pack [(70,48),(33,25),(120,73)]) (.empty 64))
    (.empty 3)) (.empty 62)) (.split 77 (.split 31 (.split 10 (.split 12 (.split 33
    (.pack [(70,48),(121,75)]) (.empty 64)) (.empty 34)) (.empty 3)) (.empty 62)) (.empty 114))))
    (.empty 73))) (.empty 56))) (.empty 0)) (.split 35 (.split 31 (.split 10 (.split 33 (.split 48
    (.pack [(90,46),(86,41),(89,44)]) (.split 63 (.pack [(106,56),(109,59),(33,25)]) (.empty 70)))
    (.empty 69)) (.empty 3)) (.split 40 (.empty 65) (.split 55 (.empty 65) (.empty 62)))) (.split 50
    (.split 44 (.split 31 (.split 10 (.split 33 (.split 48 (.pack [(90,46),(86,41)]) (.split 63
    (.pack [(106,56),(109,59)]) (.empty 70))) (.empty 69)) (.empty 3)) (.empty 62)) (.split 69 (.split 68
    (.empty 111) (.split 71 (.split 31 (.split 10 (.split 33 (.pack [(70,48),(33,25),(120,73)]) (.empty 64))
    (.empty 3)) (.empty 62)) (.split 80 (.split 31 (.split 10 (.split 12 (.split 33
    (.pack [(70,48),(121,75)]) (.empty 64)) (.empty 34)) (.empty 3)) (.empty 62)) (.empty 117))))
    (.empty 76))) (.empty 57)))) (.split 39 (.empty 83) (.split 54 (.empty 103) (.empty 61)))) (.split 41
    (.split 39 (.empty 83) (.split 44 (.split 31 (.split 10 (.split 12 (.split 33 (.empty 64) (.empty 69))
    (.empty 34)) (.empty 3)) (.split 46 (.empty 90) (.split 61 (.empty 104) (.empty 68)))) (.split 75
    (.pack [(121,77),(102,56)]) (.empty 82)))) (.split 56 (.split 8 (.split 2 (.split 20 (.split 10
    (.split 25 (.pack [(102,75),(55,27),(52,23)]) (.split 61 (.empty 49) (.empty 33))) (.split 19
    (.empty 46) (.empty 27))) (.empty 13)) (.empty 1)) (.split 20 (.split 2 (.empty 1) (.empty 13))
    (.empty 28))) (.empty 63)))) (.empty 9))

private theorem pass_quadratic_tail_49 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_49 (insert 32 (insert 5 (insert 4 (insert 0 ∅)))) (insert 16 (insert 1 (insert 11 ∅))) = true := by
  decide +kernel

private def cert_quadratic_tail_50 : Cert Face Quartet :=
  .split 16 cert_quadratic_tail_48 cert_quadratic_tail_49

private theorem pass_quadratic_tail_50 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_50 (insert 32 (insert 5 (insert 4 (insert 0 ∅)))) (insert 1 (insert 11 ∅)) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_48, pass_quadratic_tail_49⟩

private def cert_quadratic_tail_51 : Cert Face Quartet :=
  .split 1 cert_quadratic_tail_39 cert_quadratic_tail_50

private theorem pass_quadratic_tail_51 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_51 (insert 32 (insert 5 (insert 4 (insert 0 ∅)))) (insert 11 ∅) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_39, pass_quadratic_tail_50⟩

private def cert_quadratic_tail_52 : Cert Face Quartet :=
  (.empty 4)

private theorem pass_quadratic_tail_52 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_52 (insert 5 (insert 4 (insert 0 ∅))) (insert 32 (insert 11 ∅)) = true := by
  decide +kernel

private def cert_quadratic_tail_53 : Cert Face Quartet :=
  .split 32 cert_quadratic_tail_51 cert_quadratic_tail_52

private theorem pass_quadratic_tail_53 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_53 (insert 5 (insert 4 (insert 0 ∅))) (insert 11 ∅) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_51, pass_quadratic_tail_52⟩

private def cert_quadratic_tail_54 : Cert Face Quartet :=
  .split 11 cert_quadratic_tail_30 cert_quadratic_tail_53

private theorem pass_quadratic_tail_54 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_54 (insert 5 (insert 4 (insert 0 ∅))) ∅ = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_30, pass_quadratic_tail_53⟩

private def cert_quadratic_tail_55 : Cert Face Quartet :=
  (.split 25 (.split 26 (.pack [(49,20),(52,23)]) (.split 27 (.split 6 (.split 12 (.split 19 (.empty 46)
    (.split 20 (.split 18 (.empty 46) (.split 23 (.split 1 (.split 7 (.split 15 (.split 13 (.split 17
    (.split 14 (.empty 40) (.split 24 (.empty 48) (.empty 42))) (.empty 44)) (.empty 37)) (.split 36
    (.split 38 (.split 17 (.split 35 (.split 3 (.pack [(17,24),(16,44)]) (.split 14 (.split 13 (.empty 37)
    (.split 21 (.empty 48) (.empty 39))) (.empty 7))) (.empty 77)) (.empty 10)) (.empty 79)) (.empty 8)))
    (.split 28 (.split 15 (.split 13 (.split 17 (.split 10 (.split 14 (.empty 40) (.split 24 (.empty 48)
    (.empty 42))) (.split 51 (.split 14 (.empty 40) (.split 24 (.empty 48) (.empty 42))) (.empty 23)))
    (.empty 44)) (.empty 37)) (.split 36 (.split 38 (.split 17 (.split 35 (.split 3
    (.pack [(17,24),(16,44)]) (.split 14 (.split 9 (.split 24 (.empty 17) (.empty 32)) (.split 50 (.split 51
    (.split 10 (.split 13 (.empty 37) (.split 21 (.empty 48) (.empty 39))) (.empty 23)) (.empty 95))
    (.empty 22))) (.empty 7))) (.empty 77)) (.empty 10)) (.empty 79)) (.empty 8))) (.empty 0))) (.split 17
    (.split 13 (.split 15 (.split 14 (.empty 40) (.split 24 (.empty 48) (.empty 42))) (.empty 37))
    (.split 21 (.empty 48) (.empty 39))) (.split 38 (.split 35 (.split 36 (.split 7 (.split 28 (.split 16
    (.split 11 (.split 32 (.split 10 (.split 31 (.split 33 (.empty 5) (.empty 69)) (.empty 68)) (.empty 33))
    (.empty 4)) (.split 52 (.split 8 (.pack [(29,21),(28,56)]) (.split 13 (.split 66 (.empty 114)
    (.empty 38)) (.split 49 (.split 50 (.split 51 (.empty 92) (.empty 95)) (.split 64 (.empty 96)
    (.empty 91))) (.empty 21)))) (.empty 24))) (.split 73 (.empty 120) (.empty 45))) (.empty 0)) (.split 53
    (.split 50 (.split 51 (.empty 99) (.empty 95)) (.empty 97)) (.empty 25))) (.empty 75)) (.empty 77))
    (.empty 10)))) (.split 75 (.empty 52) (.empty 47)))) (.split 77 (.empty 51) (.empty 49)))) (.split 33
    (.split 11 (.split 32 (.split 48 (.empty 90) (.split 63 (.pack [(106,56),(109,59)]) (.empty 70)))
    (.empty 4)) (.split 63 (.pack [(106,56),(109,59)]) (.empty 35))) (.empty 5))) (.split 48 (.empty 90)
    (.empty 20))) (.split 83 (.pack [(110,63),(120,73)]) (.empty 55)))) (.split 46
    (.pack [(90,48),(84,41),(87,44)]) (.empty 18)))

private theorem pass_quadratic_tail_55 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_55 (insert 4 (insert 0 ∅)) (insert 5 ∅) = true := by
  decide +kernel

private def cert_quadratic_tail_56 : Cert Face Quartet :=
  .split 5 cert_quadratic_tail_54 cert_quadratic_tail_55

private theorem pass_quadratic_tail_56 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_56 (insert 4 (insert 0 ∅)) ∅ = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_54, pass_quadratic_tail_55⟩

private def cert_quadratic_tail_57 : Cert Face Quartet :=
  (.split 26 (.split 15 (.split 1 (.split 7 (.split 13 (.split 25 (.pack [(49,20),(52,23)]) (.split 27
    (.split 11 (.split 5 (.split 16 (.split 20 (.empty 49) (.split 21 (.empty 48) (.split 79 (.empty 54)
    (.empty 51)))) (.split 71 (.empty 38) (.empty 43))) (.split 32 (.split 31 (.empty 3) (.empty 68))
    (.empty 4))) (.empty 33)) (.split 83 (.empty 110) (.empty 55)))) (.split 19 (.empty 46) (.empty 37)))
    (.split 28 (.split 17 (.empty 44) (.split 53 (.split 13 (.split 50 (.split 51 (.empty 23) (.empty 95))
    (.split 70 (.empty 55) (.empty 97))) (.split 19 (.empty 46) (.empty 37))) (.empty 25))) (.empty 0)))
    (.split 36 (.split 38 (.split 13 (.split 35 (.split 25 (.pack [(49,20),(52,23)]) (.split 27 (.split 11
    (.split 5 (.split 16 (.split 20 (.empty 49) (.split 21 (.empty 48) (.split 79 (.empty 54) (.empty 51))))
    (.split 37 (.pack [(43,71),(80,73)]) (.empty 9))) (.split 32 (.split 31 (.empty 3) (.empty 68))
    (.empty 4))) (.empty 33)) (.split 83 (.empty 110) (.empty 55)))) (.split 70 (.empty 55) (.empty 77)))
    (.split 19 (.empty 46) (.empty 37))) (.empty 79)) (.empty 8))) (.split 17 (.split 25
    (.pack [(49,20),(52,23)]) (.split 27 (.split 11 (.split 5 (.split 13 (.empty 37) (.split 21 (.empty 48)
    (.empty 39))) (.split 32 (.split 31 (.empty 3) (.empty 68)) (.empty 4))) (.empty 33)) (.split 83
    (.empty 110) (.empty 55)))) (.empty 44))) (.empty 19))

private theorem pass_quadratic_tail_57 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_57 (insert 6 (insert 12 (insert 10 (insert 0 ∅)))) (insert 4 ∅) = true := by
  decide +kernel

private def cert_quadratic_tail_58 : Cert Face Quartet :=
  (.split 15 (.split 2 (.split 19 (.pack [(50,21),(46,18)]) (.split 40 (.empty 81) (.empty 12))) (.split 13
    (.split 11 (.split 27 (.split 5 (.split 20 (.split 41 (.pack [(82,75),(49,25),(54,23)]) (.empty 13))
    (.split 21 (.split 8 (.split 56 (.pack [(48,18),(102,75)]) (.empty 28)) (.empty 29)) (.split 79
    (.pack [(124,77),(86,41)]) (.empty 51)))) (.split 32 (.split 48 (.pack [(90,46),(86,41)]) (.empty 20))
    (.empty 4))) (.split 63 (.split 5 (.split 56 (.split 17 (.split 38 (.split 29 (.split 30 (.split 31
    (.empty 3) (.empty 62)) (.empty 61)) (.empty 64)) (.empty 10)) (.empty 44)) (.split 57 (.empty 103)
    (.split 79 (.pack [(124,77),(86,41)]) (.empty 106)))) (.split 32 (.split 56 (.split 17 (.split 38
    (.split 29 (.split 30 (.split 31 (.empty 3) (.empty 62)) (.empty 61)) (.empty 64)) (.empty 10))
    (.empty 44)) (.split 57 (.empty 103) (.split 79 (.pack [(124,77),(86,41)]) (.empty 106)))) (.empty 4)))
    (.empty 35))) (.split 25 (.split 26 (.empty 19) (.split 27 (.split 17 (.split 38 (.split 36 (.empty 8)
    (.empty 79)) (.empty 10)) (.empty 44)) (.split 83 (.pack [(110,63),(120,73)]) (.empty 55)))) (.split 61
    (.split 29 (.split 31 (.empty 3) (.empty 62)) (.empty 64)) (.empty 33)))) (.split 34 (.split 19
    (.pack [(50,21),(46,18)]) (.split 65 (.split 17 (.split 38 (.pack [(74,67),(114,66)]) (.empty 10))
    (.empty 44)) (.empty 37))) (.empty 6)))) (.split 51 (.split 2 (.split 19 (.pack [(50,21),(46,18)])
    (.split 40 (.empty 81) (.empty 12))) (.split 13 (.split 19 (.pack [(50,21),(46,18)]) (.split 65
    (.split 29 (.split 30 (.split 31 (.empty 3) (.empty 62)) (.empty 61)) (.empty 64)) (.empty 37)))
    (.split 34 (.split 8 (.split 29 (.split 21 (.split 31 (.empty 3) (.empty 62)) (.split 57 (.empty 103)
    (.empty 29))) (.empty 1)) (.split 49 (.split 55 (.empty 101) (.split 65 (.split 29 (.split 28 (.split 30
    (.split 31 (.empty 3) (.empty 62)) (.empty 61)) (.empty 56)) (.empty 64)) (.empty 92))) (.empty 21)))
    (.empty 6)))) (.empty 23)))

private theorem pass_quadratic_tail_58 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_58 (insert 1 (insert 7 (insert 33 (insert 12 (insert 10 (insert 0 ∅)))))) (insert 6 (insert 4 ∅)) = true := by
  decide +kernel

private def cert_quadratic_tail_59 : Cert Face Quartet :=
  (.split 28 (.split 15 (.split 36 (.split 38 (.split 17 (.split 8 (.split 21 (.split 2
    (.pack [(14,42),(12,19)]) (.split 29 (.split 31 (.empty 3) (.empty 62)) (.empty 1))) (.split 57
    (.empty 103) (.empty 29))) (.split 13 (.split 11 (.split 27 (.split 5 (.split 16 (.split 20
    (.pack [(28,56),(49,25),(38,66),(47,23)]) (.split 21 (.empty 29) (.split 79 (.pack [(124,77),(86,41)])
    (.empty 51)))) (.split 37 (.split 46 (.pack [(90,48),(84,41)]) (.split 71
    (.pack [(80,73),(114,66),(51,20),(54,23)]) (.empty 78))) (.empty 9))) (.split 32 (.split 48
    (.pack [(90,46),(86,41)]) (.empty 20)) (.empty 4))) (.split 63 (.split 5 (.split 16 (.split 56
    (.split 29 (.split 30 (.split 31 (.empty 3) (.empty 62)) (.empty 61)) (.empty 64)) (.split 57
    (.empty 103) (.split 79 (.pack [(124,77),(86,41)]) (.empty 106)))) (.split 37
    (.pack [(78,71),(106,56),(109,59)]) (.empty 9))) (.split 32 (.split 16 (.split 37
    (.pack [(78,71),(106,56),(109,59)]) (.split 52 (.split 53 (.split 56 (.split 29 (.split 30 (.split 31
    (.empty 3) (.empty 62)) (.empty 61)) (.empty 64)) (.split 57 (.empty 103) (.split 79
    (.pack [(124,77),(86,41)]) (.empty 106)))) (.split 73 (.pack [(120,71),(106,56)]) (.empty 100)))
    (.empty 59))) (.split 73 (.pack [(120,71),(106,56)]) (.empty 45))) (.empty 4))) (.empty 35))) (.split 25
    (.split 26 (.empty 19) (.split 27 (.split 5 (.pack [(18,46),(49,20),(52,23)]) (.split 48 (.empty 90)
    (.empty 20))) (.split 83 (.pack [(110,63),(120,73)]) (.empty 55)))) (.split 61 (.split 29 (.split 31
    (.empty 3) (.empty 62)) (.empty 64)) (.empty 33)))) (.split 49 (.split 19 (.empty 27) (.split 65
    (.split 29 (.split 30 (.split 31 (.empty 3) (.empty 62)) (.empty 61)) (.empty 64)) (.empty 37)))
    (.empty 21)))) (.empty 10)) (.split 53 (.split 72 (.empty 118) (.empty 79)) (.empty 60))) (.empty 8))
    (.split 51 (.split 38 (.split 17 (.split 36 (.empty 8) (.split 72 (.empty 44) (.empty 79))) (.empty 10))
    (.split 53 (.split 72 (.empty 118) (.empty 99)) (.empty 60))) (.empty 23))) (.empty 0))

private theorem pass_quadratic_tail_59 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_59 (insert 7 (insert 33 (insert 12 (insert 10 (insert 0 ∅))))) (insert 1 (insert 6 (insert 4 ∅))) = true := by
  decide +kernel

private def cert_quadratic_tail_60 : Cert Face Quartet :=
  .split 1 cert_quadratic_tail_58 cert_quadratic_tail_59

private theorem pass_quadratic_tail_60 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_60 (insert 7 (insert 33 (insert 12 (insert 10 (insert 0 ∅))))) (insert 6 (insert 4 ∅)) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_58, pass_quadratic_tail_59⟩

private def cert_quadratic_tail_61 : Cert Face Quartet :=
  (.split 11 (.split 27 (.split 5 (.split 16 (.split 20 (.split 2 (.split 19 (.empty 50) (.empty 12))
    (.split 41 (.pack [(82,75),(49,25),(54,23)]) (.empty 13))) (.split 21 (.split 8 (.split 56
    (.pack [(48,18),(102,75)]) (.empty 28)) (.empty 29)) (.split 79 (.pack [(124,77),(86,41)]) (.empty 51)))
    ) (.split 52 (.split 1 (.split 28 (.split 38 (.split 36 (.split 20 (.split 2 (.split 19 (.empty 50)
    (.empty 12)) (.split 41 (.pack [(82,75),(49,25),(54,23)]) (.empty 13))) (.split 21 (.split 8 (.split 56
    (.pack [(48,18),(102,75)]) (.empty 28)) (.empty 29)) (.split 79 (.pack [(124,77),(86,41)]) (.empty 51)))
    ) (.split 72 (.empty 118) (.empty 79))) (.empty 10)) (.empty 0)) (.split 37 (.split 20 (.split 2
    (.split 19 (.empty 50) (.empty 12)) (.split 41 (.pack [(82,75),(49,25),(54,23)]) (.empty 13)))
    (.split 21 (.split 8 (.split 56 (.pack [(48,18),(102,75)]) (.empty 28)) (.empty 29)) (.split 79
    (.pack [(124,77),(86,41)]) (.empty 51)))) (.empty 9))) (.empty 24))) (.split 32 (.split 48
    (.pack [(90,46),(86,41)]) (.empty 20)) (.empty 4))) (.split 63 (.split 5 (.split 16 (.split 56
    (.split 29 (.split 30 (.split 31 (.empty 3) (.empty 62)) (.empty 61)) (.empty 64)) (.split 57
    (.empty 103) (.split 79 (.pack [(124,77),(86,41)]) (.empty 106)))) (.split 52 (.split 73
    (.pack [(120,71),(106,56)]) (.empty 45)) (.empty 24))) (.split 32 (.split 16 (.split 56 (.split 29
    (.split 30 (.split 31 (.empty 3) (.empty 62)) (.empty 61)) (.empty 64)) (.split 57 (.empty 103)
    (.split 79 (.pack [(124,77),(86,41)]) (.empty 106)))) (.split 52 (.split 73 (.pack [(120,71),(106,56)])
    (.empty 45)) (.empty 24))) (.empty 4))) (.empty 35))) (.split 25 (.split 26 (.empty 19) (.split 27
    (.split 5 (.pack [(18,46),(49,20),(52,23)]) (.split 48 (.empty 90) (.empty 20))) (.split 83
    (.pack [(110,63),(120,73)]) (.empty 55)))) (.split 61 (.split 29 (.split 31 (.empty 3) (.empty 62))
    (.empty 64)) (.empty 33))))

private theorem pass_quadratic_tail_61 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_61 (insert 17 (insert 33 (insert 12 (insert 10 (insert 0 ∅))))) (insert 7 (insert 6 (insert 4 ∅))) = true := by
  decide +kernel

private def cert_quadratic_tail_62 : Cert Face Quartet :=
  (.split 53 (.split 11 (.split 27 (.split 5 (.split 16 (.split 20 (.split 2 (.split 19 (.empty 50)
    (.empty 12)) (.split 41 (.pack [(82,75),(49,25),(54,23)]) (.empty 13))) (.split 21 (.split 8 (.split 56
    (.pack [(48,18),(102,75)]) (.empty 28)) (.empty 29)) (.split 79 (.pack [(124,77),(86,41)]) (.empty 51)))
    ) (.split 52 (.split 73 (.split 1 (.split 28 (.split 71 (.pack [(114,66),(119,69),(51,20)]) (.split 72
    (.empty 51) (.split 83 (.empty 55) (.empty 120)))) (.empty 0)) (.split 37 (.split 71
    (.pack [(114,66),(119,69),(51,20)]) (.split 72 (.empty 51) (.split 83 (.empty 55) (.empty 120))))
    (.empty 9))) (.empty 45)) (.empty 24))) (.split 32 (.split 48 (.pack [(90,46),(86,41)]) (.empty 20))
    (.empty 4))) (.split 63 (.split 5 (.split 16 (.split 73 (.pack [(120,71),(106,56)]) (.empty 45))
    (.split 52 (.split 1 (.split 28 (.split 56 (.split 29 (.split 30 (.split 31 (.empty 3) (.empty 62))
    (.empty 61)) (.empty 64)) (.split 57 (.empty 103) (.split 79 (.pack [(124,77),(86,41)]) (.empty 106))))
    (.empty 0)) (.split 37 (.split 56 (.split 29 (.split 30 (.split 31 (.empty 3) (.empty 62)) (.empty 61))
    (.empty 64)) (.split 57 (.empty 103) (.split 79 (.pack [(124,77),(86,41)]) (.empty 106)))) (.empty 9)))
    (.empty 24))) (.split 32 (.split 16 (.split 73 (.pack [(120,71),(106,56)]) (.empty 45)) (.split 52
    (.split 56 (.split 29 (.split 30 (.split 31 (.empty 3) (.empty 62)) (.empty 61)) (.empty 64)) (.split 57
    (.empty 103) (.split 79 (.pack [(124,77),(86,41)]) (.empty 106)))) (.empty 24))) (.empty 4)))
    (.empty 35))) (.split 25 (.split 26 (.empty 19) (.split 27 (.split 5 (.pack [(18,46),(49,20),(52,23)])
    (.split 48 (.empty 90) (.empty 20))) (.split 83 (.pack [(110,63),(120,73)]) (.empty 55)))) (.split 61
    (.split 29 (.split 31 (.empty 3) (.empty 62)) (.empty 64)) (.empty 33)))) (.empty 25))

private theorem pass_quadratic_tail_62 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_62 (insert 33 (insert 12 (insert 10 (insert 0 ∅)))) (insert 17 (insert 7 (insert 6 (insert 4 ∅)))) = true := by
  decide +kernel

private def cert_quadratic_tail_63 : Cert Face Quartet :=
  .split 17 cert_quadratic_tail_61 cert_quadratic_tail_62

private theorem pass_quadratic_tail_63 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_63 (insert 33 (insert 12 (insert 10 (insert 0 ∅)))) (insert 7 (insert 6 (insert 4 ∅))) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_61, pass_quadratic_tail_62⟩

private def cert_quadratic_tail_64 : Cert Face Quartet :=
  .split 7 cert_quadratic_tail_60 cert_quadratic_tail_63

private theorem pass_quadratic_tail_64 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_64 (insert 33 (insert 12 (insert 10 (insert 0 ∅)))) (insert 6 (insert 4 ∅)) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_60, pass_quadratic_tail_63⟩

private def cert_quadratic_tail_65 : Cert Face Quartet :=
  (.empty 5)

private theorem pass_quadratic_tail_65 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_65 (insert 12 (insert 10 (insert 0 ∅))) (insert 33 (insert 6 (insert 4 ∅))) = true := by
  decide +kernel

private def cert_quadratic_tail_66 : Cert Face Quartet :=
  .split 33 cert_quadratic_tail_64 cert_quadratic_tail_65

private theorem pass_quadratic_tail_66 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_66 (insert 12 (insert 10 (insert 0 ∅))) (insert 6 (insert 4 ∅)) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_64, pass_quadratic_tail_65⟩

private def cert_quadratic_tail_67 : Cert Face Quartet :=
  .split 6 cert_quadratic_tail_57 cert_quadratic_tail_66

private theorem pass_quadratic_tail_67 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_67 (insert 12 (insert 10 (insert 0 ∅))) (insert 4 ∅) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_57, pass_quadratic_tail_66⟩

private def cert_quadratic_tail_68 : Cert Face Quartet :=
  (.split 26 (.split 6 (.split 33 (.split 29 (.split 30 (.split 31 (.empty 3) (.empty 62)) (.empty 61))
    (.empty 64)) (.empty 5)) (.empty 19)) (.empty 34))

private theorem pass_quadratic_tail_68 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_68 (insert 10 (insert 0 ∅)) (insert 12 (insert 4 ∅)) = true := by
  decide +kernel

private def cert_quadratic_tail_69 : Cert Face Quartet :=
  .split 12 cert_quadratic_tail_67 cert_quadratic_tail_68

private theorem pass_quadratic_tail_69 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_69 (insert 10 (insert 0 ∅)) (insert 4 ∅) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_67, pass_quadratic_tail_68⟩

private def cert_quadratic_tail_70 : Cert Face Quartet :=
  (.split 38 (.split 42 (.empty 83) (.split 67 (.pack [(115,65),(116,66)]) (.empty 74))) (.split 53
    (.split 7 (.split 8 (.split 19 (.pack [(50,21),(46,18)]) (.split 55 (.empty 101) (.empty 27)))
    (.split 13 (.split 15 (.split 16 (.split 5 (.split 11 (.split 14 (.split 22 (.pack [(53,24),(36,18)])
    (.split 68 (.pack [(111,64),(117,69)]) (.empty 40))) (.split 23 (.split 3 (.split 22
    (.pack [(53,24),(46,18)]) (.split 43 (.empty 47) (.empty 15))) (.split 44 (.split 9
    (.pack [(30,22),(26,18)]) (.split 59 (.pack [(82,75),(52,25)]) (.empty 31))) (.empty 16))) (.split 69
    (.split 68 (.empty 40) (.split 71 (.split 73 (.split 17 (.pack [(42,24),(112,66)]) (.empty 44))
    (.split 83 (.empty 110) (.empty 120))) (.split 80 (.split 17 (.pack [(42,24),(121,75)]) (.empty 44))
    (.empty 117)))) (.empty 41)))) (.split 32 (.split 52 (.split 48 (.pack [(90,46),(86,41),(89,44)])
    (.split 63 (.split 56 (.split 20 (.pack [(109,59),(49,25)]) (.empty 28)) (.split 57 (.empty 103)
    (.split 79 (.pack [(124,77),(86,41)]) (.empty 106)))) (.empty 70))) (.empty 24)) (.empty 4))) (.split 37
    (.split 11 (.split 32 (.split 48 (.pack [(90,46),(86,41),(89,44)]) (.split 63 (.split 12 (.split 17
    (.split 6 (.empty 5) (.empty 10)) (.empty 25)) (.split 27 (.split 6 (.pack [(19,26),(106,56)])
    (.empty 20)) (.empty 35))) (.empty 70))) (.empty 4)) (.split 52 (.split 32 (.split 48
    (.pack [(90,46),(86,41),(89,44)]) (.split 63 (.split 56 (.split 20 (.pack [(109,59),(49,25)])
    (.empty 28)) (.split 57 (.empty 103) (.split 79 (.pack [(124,77),(86,41)]) (.empty 106)))) (.empty 70)))
    (.empty 59)) (.empty 24))) (.empty 9))) (.split 20 (.split 25 (.split 26 (.empty 47) (.split 27
    (.split 17 (.split 6 (.empty 19) (.empty 10)) (.empty 44)) (.split 83 (.empty 110) (.empty 55))))
    (.split 71 (.pack [(49,77),(120,73),(47,23)]) (.empty 43))) (.split 66 (.split 25
    (.pack [(49,77),(55,27),(52,23)]) (.split 71 (.split 73 (.pack [(116,79),(119,69)]) (.split 83
    (.empty 110) (.empty 120))) (.empty 43))) (.empty 38)))) (.split 19 (.pack [(50,21),(46,18)]) (.split 65
    (.split 35 (.split 36 (.empty 79) (.empty 75)) (.split 64 (.empty 112) (.empty 71))) (.empty 37))))
    (.split 49 (.split 57 (.empty 103) (.split 67 (.pack [(74,42),(115,65)]) (.empty 94))) (.empty 21))))
    (.split 12 (.split 32 (.split 48 (.pack [(90,46),(86,41),(89,44)]) (.split 63 (.split 11 (.split 16
    (.split 5 (.empty 4) (.split 37 (.split 52 (.empty 24) (.split 73 (.pack [(120,71),(106,56)])
    (.empty 100))) (.empty 9))) (.split 52 (.split 56 (.split 59 (.split 35 (.split 36 (.empty 72)
    (.empty 75)) (.empty 71)) (.split 82 (.empty 89) (.empty 109))) (.split 57 (.empty 103) (.split 79
    (.pack [(124,77),(86,41)]) (.empty 106)))) (.empty 24))) (.split 27 (.split 56
    (.pack [(109,59),(51,20)]) (.split 79 (.empty 124) (.empty 106))) (.empty 35))) (.empty 70))) (.split 41
    (.split 44 (.split 50 (.split 51 (.empty 99) (.empty 95)) (.split 70 (.split 35 (.split 36 (.empty 72)
    (.empty 75)) (.empty 71)) (.empty 97))) (.split 59 (.split 39 (.empty 83) (.split 75 (.empty 121)
    (.empty 82))) (.empty 66))) (.split 56 (.split 44 (.split 39 (.empty 83) (.split 75 (.empty 121)
    (.empty 82))) (.split 59 (.split 37 (.split 35 (.split 36 (.empty 72) (.empty 75)) (.split 69
    (.pack [(71,64),(117,71)]) (.empty 76))) (.split 66 (.split 71 (.empty 120) (.empty 114)) (.empty 73)))
    (.empty 66))) (.empty 63)))) (.split 17 (.split 6 (.split 26 (.split 35 (.split 36 (.empty 72)
    (.empty 75)) (.split 64 (.empty 111) (.empty 71))) (.empty 19)) (.empty 10)) (.empty 25)))) (.empty 60))
    )

private theorem pass_quadratic_tail_70 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_70 (insert 34 (insert 1 (insert 28 (insert 30 (insert 29 (insert 33 (insert 31 (insert 0 ∅)))))))) (insert 10 (insert 4 ∅)) = true := by
  decide +kernel

private def cert_quadratic_tail_71 : Cert Face Quartet :=
  (.split 49 (.split 2 (.split 19 (.pack [(50,21),(46,18)]) (.split 40 (.empty 81) (.empty 12))) (.split 13
    (.split 7 (.split 38 (.split 36 (.split 15 (.empty 8) (.split 19 (.pack [(50,21),(46,18)]) (.split 65
    (.split 35 (.split 3 (.pack [(15,22),(11,18)]) (.split 14 (.split 18 (.empty 46) (.split 64 (.empty 112)
    (.empty 36))) (.empty 7))) (.split 70 (.empty 114) (.empty 77))) (.empty 37)))) (.split 72 (.empty 118)
    (.empty 79))) (.split 53 (.split 57 (.empty 103) (.split 67 (.pack [(115,65),(116,66)]) (.empty 94)))
    (.empty 60))) (.split 8 (.split 19 (.pack [(50,21),(46,18)]) (.split 55 (.empty 101) (.empty 27)))
    (.empty 21))) (.empty 6))) (.empty 56))

private theorem pass_quadratic_tail_71 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_71 (insert 1 (insert 28 (insert 30 (insert 29 (insert 33 (insert 31 (insert 0 ∅))))))) (insert 34 (insert 10 (insert 4 ∅))) = true := by
  decide +kernel

private def cert_quadratic_tail_72 : Cert Face Quartet :=
  .split 34 cert_quadratic_tail_70 cert_quadratic_tail_71

private theorem pass_quadratic_tail_72 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_72 (insert 1 (insert 28 (insert 30 (insert 29 (insert 33 (insert 31 (insert 0 ∅))))))) (insert 10 (insert 4 ∅)) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_70, pass_quadratic_tail_71⟩

private def cert_quadratic_tail_73 : Cert Face Quartet :=
  (.split 7 (.split 34 (.split 38 (.split 42 (.empty 83) (.split 67 (.pack [(115,65),(116,66)]) (.empty 74))
    ) (.split 53 (.split 8 (.split 19 (.pack [(50,21),(46,18)]) (.split 55 (.empty 101) (.empty 27)))
    (.split 13 (.split 2 (.split 19 (.pack [(50,21),(46,18)]) (.split 40 (.empty 81) (.empty 12)))
    (.empty 6)) (.split 49 (.split 57 (.empty 103) (.split 67 (.pack [(74,42),(115,65)]) (.empty 94)))
    (.empty 21)))) (.empty 60))) (.split 49 (.split 38 (.split 6 (.split 26 (.split 36 (.split 15 (.split 13
    (.split 35 (.split 50 (.empty 57) (.split 64 (.empty 111) (.empty 91))) (.split 70 (.empty 55)
    (.empty 77))) (.split 19 (.empty 46) (.empty 37))) (.empty 8)) (.empty 79)) (.empty 19)) (.split 17
    (.split 12 (.split 36 (.split 15 (.split 13 (.split 16 (.split 11 (.split 27 (.split 5 (.split 20
    (.split 66 (.split 2 (.empty 6) (.split 41 (.pack [(114,71),(82,75)]) (.empty 13))) (.empty 38))
    (.split 21 (.split 8 (.empty 21) (.empty 29)) (.split 79 (.pack [(124,77),(86,41)]) (.empty 51))))
    (.split 32 (.split 48 (.pack [(90,46),(86,41)]) (.empty 20)) (.empty 4))) (.split 63 (.split 5
    (.split 56 (.split 59 (.split 14 (.empty 36) (.empty 42)) (.split 82 (.empty 89) (.empty 109)))
    (.split 57 (.empty 103) (.split 79 (.pack [(124,77),(86,41)]) (.empty 106)))) (.split 32 (.split 37
    (.pack [(78,71),(106,56),(109,59)]) (.split 52 (.split 53 (.split 57 (.empty 103) (.split 67 (.empty 74)
    (.empty 94))) (.split 73 (.pack [(120,71),(106,56)]) (.empty 100))) (.empty 59))) (.empty 4)))
    (.empty 35))) (.split 52 (.split 14 (.split 22 (.pack [(53,24),(36,18)]) (.split 68
    (.pack [(111,64),(117,69)]) (.empty 40))) (.split 23 (.split 24 (.pack [(48,18),(52,25),(54,27)])
    (.split 70 (.split 50 (.split 9 (.empty 32) (.empty 22)) (.split 64 (.empty 36) (.empty 91)))
    (.empty 42))) (.split 69 (.split 24 (.pack [(117,71),(48,18),(112,66)]) (.split 70
    (.pack [(117,71),(119,73)]) (.empty 42))) (.empty 41)))) (.empty 24))) (.split 20 (.split 25 (.split 27
    (.split 5 (.pack [(18,46),(47,23)]) (.split 48 (.empty 86) (.empty 20))) (.split 73
    (.pack [(55,83),(119,69)]) (.empty 45))) (.split 71 (.pack [(49,77),(120,73),(47,23)]) (.empty 43)))
    (.split 66 (.split 25 (.pack [(49,77),(45,27),(52,23)]) (.split 71 (.split 73
    (.pack [(116,79),(119,69)]) (.split 83 (.empty 45) (.empty 120))) (.empty 43))) (.empty 38))))
    (.split 19 (.pack [(39,21),(46,18)]) (.split 65 (.split 21 (.empty 48) (.split 67 (.empty 74)
    (.empty 39))) (.empty 37)))) (.empty 8)) (.split 72 (.empty 118) (.empty 79))) (.split 53 (.split 57
    (.empty 103) (.split 67 (.pack [(74,42),(115,65)]) (.empty 94))) (.empty 25))) (.empty 10))) (.split 53
    (.split 57 (.empty 103) (.split 67 (.pack [(115,65),(116,66)]) (.empty 94))) (.empty 60))) (.empty 56)))
    (.empty 0))

private theorem pass_quadratic_tail_73 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_73 (insert 28 (insert 30 (insert 29 (insert 33 (insert 31 (insert 0 ∅)))))) (insert 1 (insert 10 (insert 4 ∅))) = true := by
  decide +kernel

private def cert_quadratic_tail_74 : Cert Face Quartet :=
  .split 1 cert_quadratic_tail_72 cert_quadratic_tail_73

private theorem pass_quadratic_tail_74 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_74 (insert 28 (insert 30 (insert 29 (insert 33 (insert 31 (insert 0 ∅)))))) (insert 10 (insert 4 ∅)) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_72, pass_quadratic_tail_73⟩

private def cert_quadratic_tail_75 : Cert Face Quartet :=
  (.split 32 (.split 48 (.pack [(90,46),(86,41),(89,44)]) (.split 63 (.split 36 (.split 51 (.split 1
    (.split 7 (.split 3 (.pack [(15,22),(106,56),(109,59)]) (.split 14 (.split 38 (.split 56 (.split 59
    (.split 2 (.empty 11) (.split 13 (.empty 36) (.split 34 (.empty 72) (.empty 6)))) (.split 82 (.empty 89)
    (.empty 109))) (.split 57 (.empty 103) (.split 79 (.pack [(124,77),(86,41)]) (.empty 106)))) (.split 72
    (.empty 106) (.empty 79))) (.empty 7))) (.empty 0)) (.split 15 (.split 38 (.split 6
    (.pack [(19,26),(106,56)]) (.split 17 (.split 56 (.split 59 (.split 13 (.split 14 (.empty 36)
    (.empty 42)) (.empty 37)) (.split 82 (.empty 89) (.empty 109))) (.split 57 (.empty 103) (.split 79
    (.pack [(124,77),(86,41)]) (.empty 106)))) (.empty 10))) (.split 72 (.empty 106) (.empty 79)))
    (.empty 8))) (.empty 58)) (.split 68 (.empty 106) (.empty 75))) (.empty 70))) (.split 41 (.split 44
    (.split 36 (.split 51 (.split 38 (.split 1 (.split 7 (.split 3 (.split 22 (.empty 46) (.empty 15))
    (.split 14 (.split 5 (.split 11 (.split 37 (.split 16 (.split 52 (.split 46 (.empty 18) (.split 71
    (.pack [(80,73),(114,66)]) (.empty 78))) (.empty 59)) (.empty 9)) (.split 69 (.pack [(117,71),(112,66)])
    (.empty 76))) (.empty 4)) (.split 23 (.split 25 (.empty 55) (.split 80 (.empty 47) (.empty 52)))
    (.empty 16))) (.empty 7))) (.empty 0)) (.split 15 (.split 17 (.split 13 (.split 37 (.split 52 (.split 46
    (.empty 68) (.split 71 (.pack [(80,73),(114,66)]) (.empty 78))) (.empty 59)) (.split 69
    (.pack [(117,71),(112,66)]) (.empty 76))) (.split 19 (.empty 39) (.empty 37))) (.empty 44)) (.empty 8)))
    (.empty 79)) (.empty 58)) (.empty 75)) (.split 59 (.split 36 (.split 51 (.split 38 (.split 39
    (.empty 83) (.split 75 (.empty 121) (.empty 82))) (.empty 79)) (.empty 58)) (.empty 75)) (.empty 66)))
    (.split 56 (.split 44 (.split 36 (.split 51 (.split 38 (.split 39 (.empty 83) (.split 75 (.empty 121)
    (.empty 82))) (.empty 79)) (.empty 58)) (.empty 75)) (.split 59 (.split 36 (.split 51 (.split 38
    (.split 1 (.split 7 (.split 3 (.split 22 (.empty 46) (.empty 15)) (.split 14 (.split 2
    (.pack [(12,19),(11,18)]) (.split 13 (.split 18 (.empty 46) (.split 64 (.empty 111) (.empty 36)))
    (.split 34 (.empty 72) (.empty 6)))) (.empty 7))) (.empty 0)) (.split 15 (.split 17 (.split 13 (.split 8
    (.split 19 (.empty 37) (.empty 27)) (.split 11 (.split 5 (.split 16 (.split 14 (.pack [(40,22),(36,18)])
    (.split 23 (.pack [(42,24),(52,25)]) (.split 69 (.pack [(42,24),(117,71)]) (.empty 41)))) (.split 37
    (.pack [(78,71),(80,73),(38,20)]) (.empty 9))) (.empty 4)) (.split 20 (.split 25 (.empty 55) (.split 77
    (.empty 47) (.empty 49))) (.empty 28)))) (.split 19 (.empty 39) (.empty 37))) (.empty 44)) (.empty 8)))
    (.empty 79)) (.empty 58)) (.empty 75)) (.empty 66))) (.empty 63))))

private theorem pass_quadratic_tail_75 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_75 (insert 35 (insert 30 (insert 29 (insert 33 (insert 31 (insert 0 ∅)))))) (insert 28 (insert 10 (insert 4 ∅))) = true := by
  decide +kernel

private def cert_quadratic_tail_76 : Cert Face Quartet :=
  (.split 50 (.split 32 (.split 48 (.pack [(90,46),(86,41),(89,44)]) (.split 63 (.split 51 (.split 36
    (.split 1 (.split 7 (.split 9 (.pack [(30,22),(106,56),(109,59)]) (.split 14 (.split 38
    (.pack [(77,70),(106,56),(109,59)]) (.split 72 (.empty 106) (.empty 79))) (.empty 22))) (.empty 0))
    (.split 15 (.split 38 (.pack [(77,70),(106,56),(109,59)]) (.split 72 (.empty 106) (.empty 79)))
    (.empty 8))) (.empty 58)) (.split 68 (.empty 106) (.empty 95))) (.empty 70))) (.split 41 (.split 44
    (.split 51 (.split 36 (.split 38 (.split 70 (.split 1 (.split 7 (.split 2 (.empty 12) (.split 5
    (.split 11 (.split 13 (.split 15 (.empty 8) (.empty 37)) (.split 34 (.empty 71) (.empty 6))) (.empty 4))
    (.empty 13))) (.empty 0)) (.split 15 (.split 13 (.split 16 (.split 14 (.empty 36) (.empty 41))
    (.empty 38)) (.empty 37)) (.empty 8))) (.empty 77)) (.empty 79)) (.empty 58)) (.empty 95)) (.split 59
    (.split 51 (.split 36 (.split 38 (.pack [(77,70),(82,75)]) (.empty 79)) (.empty 58)) (.empty 95))
    (.empty 66))) (.split 56 (.split 44 (.split 51 (.split 36 (.split 38 (.pack [(77,70),(82,75)])
    (.empty 79)) (.empty 58)) (.empty 95)) (.split 59 (.split 51 (.split 36 (.split 38 (.split 70 (.split 52
    (.empty 98) (.empty 96)) (.empty 77)) (.empty 79)) (.empty 58)) (.empty 95)) (.empty 66))) (.empty 63)))
    ) (.empty 57))

private theorem pass_quadratic_tail_76 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_76 (insert 30 (insert 29 (insert 33 (insert 31 (insert 0 ∅))))) (insert 35 (insert 28 (insert 10 (insert 4 ∅)))) = true := by
  decide +kernel

private def cert_quadratic_tail_77 : Cert Face Quartet :=
  .split 35 cert_quadratic_tail_75 cert_quadratic_tail_76

private theorem pass_quadratic_tail_77 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_77 (insert 30 (insert 29 (insert 33 (insert 31 (insert 0 ∅))))) (insert 28 (insert 10 (insert 4 ∅))) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_75, pass_quadratic_tail_76⟩

private def cert_quadratic_tail_78 : Cert Face Quartet :=
  .split 28 cert_quadratic_tail_74 cert_quadratic_tail_77

private theorem pass_quadratic_tail_78 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_78 (insert 30 (insert 29 (insert 33 (insert 31 (insert 0 ∅))))) (insert 10 (insert 4 ∅)) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_74, pass_quadratic_tail_77⟩

private def cert_quadratic_tail_79 : Cert Face Quartet :=
  (.split 39 (.empty 67) (.split 54 (.empty 67) (.empty 61)))

private theorem pass_quadratic_tail_79 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_79 (insert 29 (insert 33 (insert 31 (insert 0 ∅)))) (insert 30 (insert 10 (insert 4 ∅))) = true := by
  decide +kernel

private def cert_quadratic_tail_80 : Cert Face Quartet :=
  .split 30 cert_quadratic_tail_78 cert_quadratic_tail_79

private theorem pass_quadratic_tail_80 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_80 (insert 29 (insert 33 (insert 31 (insert 0 ∅)))) (insert 10 (insert 4 ∅)) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_78, pass_quadratic_tail_79⟩

private def cert_quadratic_tail_81 : Cert Face Quartet :=
  (.split 42 (.empty 83) (.split 57 (.empty 103) (.empty 64)))

private theorem pass_quadratic_tail_81 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_81 (insert 33 (insert 31 (insert 0 ∅))) (insert 29 (insert 10 (insert 4 ∅))) = true := by
  decide +kernel

private def cert_quadratic_tail_82 : Cert Face Quartet :=
  .split 29 cert_quadratic_tail_80 cert_quadratic_tail_81

private theorem pass_quadratic_tail_82 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_82 (insert 33 (insert 31 (insert 0 ∅))) (insert 10 (insert 4 ∅)) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_80, pass_quadratic_tail_81⟩

private def cert_quadratic_tail_83 : Cert Face Quartet :=
  (.empty 69)

private theorem pass_quadratic_tail_83 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_83 (insert 31 (insert 0 ∅)) (insert 33 (insert 10 (insert 4 ∅))) = true := by
  decide +kernel

private def cert_quadratic_tail_84 : Cert Face Quartet :=
  .split 33 cert_quadratic_tail_82 cert_quadratic_tail_83

private theorem pass_quadratic_tail_84 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_84 (insert 31 (insert 0 ∅)) (insert 10 (insert 4 ∅)) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_82, pass_quadratic_tail_83⟩

private def cert_quadratic_tail_85 : Cert Face Quartet :=
  (.empty 3)

private theorem pass_quadratic_tail_85 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_85 (insert 0 ∅) (insert 31 (insert 10 (insert 4 ∅))) = true := by
  decide +kernel

private def cert_quadratic_tail_86 : Cert Face Quartet :=
  .split 31 cert_quadratic_tail_84 cert_quadratic_tail_85

private theorem pass_quadratic_tail_86 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_86 (insert 0 ∅) (insert 10 (insert 4 ∅)) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_84, pass_quadratic_tail_85⟩

private def cert_quadratic_tail_87 : Cert Face Quartet :=
  .split 10 cert_quadratic_tail_69 cert_quadratic_tail_86

private theorem pass_quadratic_tail_87 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_87 (insert 0 ∅) (insert 4 ∅) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_69, pass_quadratic_tail_86⟩

private def cert_quadratic_tail_88 : Cert Face Quartet :=
  .split 4 cert_quadratic_tail_56 cert_quadratic_tail_87

private theorem pass_quadratic_tail_88 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_88 (insert 0 ∅) ∅ = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_56, pass_quadratic_tail_87⟩

private def cert_quadratic_tail_89 : Cert Face Quartet :=
  (.split 5 (.split 20 (.split 23 (.split 19 (.empty 50) (.split 25 (.split 13 (.split 17 (.split 27
    (.split 6 (.pack [(14,21),(17,24)]) (.split 38 (.split 35 (.split 36 (.split 14 (.empty 40) (.split 24
    (.empty 17) (.empty 42))) (.empty 75)) (.empty 77)) (.empty 10))) (.split 83 (.empty 110) (.empty 55)))
    (.empty 44)) (.empty 37)) (.split 77 (.pack [(52,80),(114,66)]) (.empty 49)))) (.split 44 (.split 18
    (.empty 11) (.split 75 (.pack [(121,77),(102,56)]) (.empty 47))) (.empty 16))) (.split 41 (.split 23
    (.split 18 (.empty 11) (.split 75 (.pack [(121,77),(102,56)]) (.empty 47))) (.split 44 (.split 17
    (.split 6 (.pack [(14,21),(17,24)]) (.split 38 (.split 36 (.split 13 (.split 16 (.split 14
    (.pack [(40,22),(36,18)]) (.split 69 (.pack [(42,24),(117,71)]) (.empty 41))) (.split 66
    (.pack [(114,71),(45,27)]) (.empty 38))) (.split 19 (.empty 39) (.empty 37))) (.empty 79)) (.empty 10)))
    (.empty 44)) (.empty 16))) (.empty 13))) (.split 25 (.split 26 (.pack [(49,20),(52,23)]) (.split 27
    (.split 17 (.split 6 (.pack [(14,21),(17,24)]) (.split 38 (.split 48 (.empty 90) (.empty 20))
    (.empty 10))) (.empty 44)) (.split 83 (.pack [(110,63),(120,73)]) (.empty 55)))) (.split 46
    (.pack [(90,48),(84,41),(87,44)]) (.empty 18))))

private theorem pass_quadratic_tail_89 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_89 (insert 15 (insert 4 (insert 3 (insert 2 (insert 1 ∅))))) (insert 0 ∅) = true := by
  decide +kernel

private def cert_quadratic_tail_90 : Cert Face Quartet :=
  (.split 36 (.split 38 (.split 5 (.split 20 (.split 23 (.split 19 (.empty 50) (.split 25 (.split 27
    (.split 35 (.split 16 (.split 11 (.split 32 (.split 10 (.split 31 (.split 12 (.split 33 (.split 29
    (.split 30 (.split 48 (.empty 86) (.split 63 (.empty 35) (.empty 70))) (.empty 61)) (.empty 64))
    (.empty 69)) (.empty 34)) (.empty 3)) (.empty 33)) (.empty 4)) (.split 12 (.split 7 (.split 52 (.split 8
    (.pack [(29,21),(28,56)]) (.split 13 (.empty 37) (.split 49 (.split 50 (.split 51 (.empty 92)
    (.empty 95)) (.split 64 (.empty 96) (.empty 91))) (.empty 21)))) (.empty 24)) (.split 17 (.split 13
    (.empty 37) (.split 21 (.empty 48) (.empty 39))) (.split 53 (.split 50 (.split 51 (.empty 99)
    (.empty 95)) (.empty 97)) (.empty 25)))) (.split 63 (.empty 106) (.empty 35)))) (.split 71 (.empty 114)
    (.empty 43))) (.empty 77)) (.split 83 (.empty 110) (.empty 55))) (.split 77 (.pack [(52,80),(114,66)])
    (.empty 49)))) (.split 44 (.split 18 (.empty 11) (.split 75 (.pack [(121,77),(102,56)]) (.empty 47)))
    (.empty 16))) (.split 41 (.split 23 (.split 18 (.empty 11) (.split 75 (.pack [(121,77),(102,56)])
    (.empty 47))) (.split 44 (.split 35 (.split 37 (.split 16 (.split 46 (.empty 80) (.split 71
    (.pack [(43,25),(80,73)]) (.empty 78))) (.empty 9)) (.split 69 (.pack [(117,71),(112,66)]) (.empty 76)))
    (.split 70 (.split 29 (.split 30 (.split 31 (.split 33 (.split 6 (.empty 14) (.split 12 (.split 28
    (.split 34 (.empty 71) (.split 49 (.split 50 (.split 52 (.split 51 (.empty 58) (.empty 95)) (.empty 93))
    (.empty 91)) (.empty 56))) (.split 50 (.split 51 (.split 7 (.split 9 (.empty 32) (.split 14 (.empty 7)
    (.empty 22))) (.split 10 (.split 11 (.empty 35) (.empty 33)) (.empty 23))) (.empty 58)) (.empty 57)))
    (.empty 5))) (.empty 64)) (.empty 62)) (.empty 61)) (.split 32 (.split 31 (.split 33 (.empty 64)
    (.empty 69)) (.empty 68)) (.empty 63))) (.empty 77))) (.empty 16))) (.empty 13))) (.split 25 (.split 16
    (.split 37 (.pack [(78,71),(80,73),(55,27),(49,20),(52,23)]) (.empty 9)) (.split 71 (.split 73
    (.pack [(114,66),(119,69),(55,27)]) (.split 83 (.empty 49) (.empty 120))) (.empty 43))) (.split 46
    (.pack [(90,48),(84,41),(87,44)]) (.empty 18)))) (.split 72 (.empty 118) (.empty 79))) (.empty 8))

private theorem pass_quadratic_tail_90 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_90 (insert 4 (insert 3 (insert 2 (insert 1 ∅)))) (insert 15 (insert 0 ∅)) = true := by
  decide +kernel

private def cert_quadratic_tail_91 : Cert Face Quartet :=
  .split 15 cert_quadratic_tail_89 cert_quadratic_tail_90

private theorem pass_quadratic_tail_91 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_91 (insert 4 (insert 3 (insert 2 (insert 1 ∅)))) (insert 0 ∅) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_89, pass_quadratic_tail_90⟩

private def cert_quadratic_tail_92 : Cert Face Quartet :=
  (.split 19 (.pack [(15,22),(50,21)]) (.split 40 (.empty 15) (.empty 12)))

private theorem pass_quadratic_tail_92 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_92 (insert 3 (insert 2 (insert 1 ∅))) (insert 4 (insert 0 ∅)) = true := by
  decide +kernel

private def cert_quadratic_tail_93 : Cert Face Quartet :=
  .split 4 cert_quadratic_tail_91 cert_quadratic_tail_92

private theorem pass_quadratic_tail_93 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_93 (insert 3 (insert 2 (insert 1 ∅))) (insert 0 ∅) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_91, pass_quadratic_tail_92⟩

private def cert_quadratic_tail_94 : Cert Face Quartet :=
  (.split 18 (.split 4 (.split 15 (.split 19 (.empty 50) (.split 22 (.empty 15) (.split 74 (.empty 121)
    (.empty 46)))) (.split 36 (.split 38 (.split 19 (.empty 50) (.split 22 (.empty 15) (.split 74
    (.empty 121) (.empty 46)))) (.split 72 (.empty 46) (.empty 79))) (.empty 8))) (.split 19 (.empty 50)
    (.empty 12))) (.split 39 (.empty 83) (.empty 11)))

private theorem pass_quadratic_tail_94 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_94 (insert 2 (insert 1 ∅)) (insert 3 (insert 0 ∅)) = true := by
  decide +kernel

private def cert_quadratic_tail_95 : Cert Face Quartet :=
  .split 3 cert_quadratic_tail_93 cert_quadratic_tail_94

private theorem pass_quadratic_tail_95 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_95 (insert 2 (insert 1 ∅)) (insert 0 ∅) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_93, pass_quadratic_tail_94⟩

private def cert_quadratic_tail_96 : Cert Face Quartet :=
  (.split 16 (.split 5 (.split 11 (.split 32 (.split 14 (.split 22 (.pack [(53,24),(36,18)]) (.split 68
    (.pack [(111,64),(117,69)]) (.empty 40))) (.split 23 (.split 3 (.split 18 (.split 19 (.empty 37)
    (.split 22 (.empty 53) (.empty 46))) (.split 39 (.empty 83) (.empty 11))) (.split 44 (.split 9
    (.split 10 (.split 12 (.pack [(32,24),(82,75),(52,25)]) (.split 26 (.empty 47) (.empty 34))) (.split 22
    (.empty 46) (.empty 30))) (.split 59 (.pack [(82,75),(52,25)]) (.empty 31))) (.empty 16))) (.split 69
    (.split 68 (.empty 40) (.split 71 (.split 73 (.split 17 (.pack [(42,24),(112,66)]) (.empty 44))
    (.split 83 (.empty 110) (.empty 120))) (.split 80 (.split 17 (.pack [(42,24),(121,75)]) (.empty 44))
    (.empty 117)))) (.empty 41)))) (.empty 4)) (.split 52 (.split 14 (.split 22 (.pack [(53,24),(36,18)])
    (.split 68 (.pack [(111,64),(117,69)]) (.empty 40))) (.split 23 (.split 3 (.split 18 (.split 19
    (.empty 37) (.split 22 (.empty 53) (.empty 46))) (.split 39 (.empty 83) (.empty 11))) (.split 44
    (.split 17 (.pack [(42,24),(82,75),(52,25)]) (.split 26 (.empty 45) (.empty 44))) (.empty 16)))
    (.split 69 (.split 68 (.empty 40) (.split 71 (.split 73 (.split 17 (.pack [(42,24),(112,66)])
    (.empty 44)) (.split 83 (.empty 110) (.empty 120))) (.split 80 (.split 17 (.pack [(42,24),(121,75)])
    (.empty 44)) (.empty 117)))) (.empty 41)))) (.empty 24))) (.split 37 (.split 11 (.split 14 (.split 22
    (.pack [(53,24),(36,18)]) (.split 68 (.pack [(111,64),(117,69)]) (.empty 40))) (.split 23 (.split 9
    (.split 22 (.pack [(53,24),(46,18)]) (.split 25 (.split 71 (.pack [(120,73),(114,66),(55,27)])
    (.empty 43)) (.split 80 (.split 10 (.split 12 (.pack [(32,24),(121,75)]) (.empty 34)) (.empty 30))
    (.empty 52)))) (.split 59 (.split 17 (.pack [(42,24),(102,75),(52,25)]) (.split 26 (.empty 45)
    (.empty 44))) (.empty 31))) (.split 69 (.split 68 (.empty 40) (.split 71 (.split 73 (.split 17
    (.pack [(42,24),(112,66)]) (.empty 44)) (.split 83 (.empty 110) (.empty 120))) (.split 80 (.split 17
    (.pack [(42,24),(121,75)]) (.empty 44)) (.empty 117)))) (.empty 41)))) (.split 52 (.split 14 (.split 22
    (.pack [(53,24),(36,18)]) (.split 68 (.pack [(111,64),(117,69)]) (.empty 40))) (.split 23 (.split 22
    (.pack [(53,24),(46,18)]) (.split 25 (.split 71 (.pack [(120,73),(114,66),(55,27)]) (.empty 43))
    (.split 80 (.split 17 (.pack [(42,24),(121,75)]) (.empty 44)) (.empty 52)))) (.split 69 (.split 68
    (.empty 40) (.split 71 (.split 73 (.split 17 (.pack [(42,24),(112,66)]) (.empty 44)) (.split 83
    (.empty 110) (.empty 120))) (.split 80 (.split 17 (.pack [(42,24),(121,75)]) (.empty 44)) (.empty 117)))
    ) (.empty 41)))) (.empty 24))) (.empty 9))) (.split 20 (.split 25 (.split 26 (.empty 47) (.split 27
    (.split 17 (.split 6 (.split 4 (.split 12 (.split 33 (.split 29 (.split 8 (.split 21 (.empty 14)
    (.empty 29)) (.empty 1)) (.empty 64)) (.empty 5)) (.split 53 (.split 11 (.split 8 (.split 9 (.split 23
    (.split 10 (.empty 34) (.empty 27)) (.split 59 (.empty 52) (.empty 31))) (.split 18 (.empty 46)
    (.empty 26))) (.split 56 (.pack [(102,75),(52,23)]) (.empty 28))) (.split 63 (.empty 106) (.empty 35)))
    (.empty 25))) (.empty 19)) (.split 38 (.split 36 (.split 4 (.split 5 (.split 41
    (.pack [(82,75),(52,23)]) (.empty 13)) (.split 48 (.empty 86) (.empty 20))) (.empty 8)) (.empty 79))
    (.empty 10))) (.empty 44)) (.split 83 (.empty 110) (.empty 55)))) (.split 71
    (.pack [(49,77),(120,73),(47,23)]) (.empty 43))) (.split 66 (.split 25 (.pack [(49,77),(55,27),(52,23)])
    (.split 71 (.split 73 (.pack [(116,79),(119,69)]) (.split 83 (.empty 110) (.empty 120))) (.empty 43)))
    (.empty 38))))

private theorem pass_quadratic_tail_96 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_96 (insert 7 (insert 15 (insert 13 (insert 1 ∅)))) (insert 2 (insert 0 ∅)) = true := by
  decide +kernel

private def cert_quadratic_tail_97 : Cert Face Quartet :=
  (.split 12 (.split 17 (.split 6 (.split 33 (.split 4 (.split 31 (.split 5 (.split 27 (.split 20 (.split 41
    (.pack [(82,75),(49,25),(54,23)]) (.empty 13)) (.split 21 (.empty 14) (.split 79
    (.pack [(124,77),(86,41)]) (.empty 51)))) (.split 48 (.pack [(90,46),(86,41),(89,44)]) (.empty 20)))
    (.split 25 (.split 26 (.empty 19) (.split 27 (.split 19 (.empty 12) (.split 20 (.split 29 (.split 8
    (.split 21 (.empty 14) (.empty 29)) (.empty 1)) (.empty 64)) (.split 77 (.empty 51) (.empty 49))))
    (.split 83 (.pack [(110,63),(120,73)]) (.empty 55)))) (.split 46 (.pack [(90,48),(84,41),(87,44)])
    (.empty 18)))) (.empty 3)) (.split 26 (.empty 44) (.empty 19))) (.empty 5)) (.split 38 (.split 36
    (.split 4 (.split 31 (.split 33 (.split 28 (.split 5 (.split 11 (.split 32 (.split 48
    (.pack [(90,46),(86,41),(89,44)]) (.split 63 (.split 16 (.split 37 (.pack [(78,71),(106,56),(109,59)])
    (.split 52 (.empty 24) (.empty 59))) (.split 52 (.pack [(106,56),(109,59),(43,25)]) (.empty 24)))
    (.empty 70))) (.empty 4)) (.split 25 (.split 26 (.empty 44) (.split 27 (.split 19 (.empty 12) (.split 20
    (.split 41 (.pack [(82,75),(52,23)]) (.empty 13)) (.split 77 (.empty 51) (.empty 49)))) (.split 83
    (.pack [(110,63),(120,73)]) (.empty 55)))) (.split 61 (.split 29 (.split 8
    (.pack [(29,21),(104,56),(107,59)]) (.empty 1)) (.empty 64)) (.empty 33)))) (.split 25 (.split 26
    (.empty 44) (.split 27 (.split 48 (.empty 90) (.empty 20)) (.split 83 (.pack [(110,63),(120,73)])
    (.empty 55)))) (.split 46 (.pack [(90,48),(84,41),(87,44)]) (.empty 18)))) (.split 51 (.empty 23)
    (.empty 58))) (.empty 69)) (.empty 3)) (.empty 8)) (.split 72 (.empty 118) (.empty 79))) (.empty 10)))
    (.split 53 (.split 26 (.split 4 (.split 31 (.split 33 (.split 29 (.split 8 (.split 21 (.empty 39)
    (.empty 29)) (.empty 1)) (.empty 64)) (.empty 69)) (.empty 3)) (.split 6 (.split 33 (.split 29 (.split 8
    (.split 21 (.empty 14) (.empty 29)) (.empty 1)) (.empty 64)) (.empty 5)) (.empty 19))) (.split 72
    (.empty 118) (.empty 44))) (.empty 25))) (.split 26 (.split 4 (.split 31 (.split 33 (.split 6
    (.empty 19) (.empty 5)) (.empty 69)) (.empty 3)) (.split 6 (.split 25 (.pack [(49,20),(52,23)])
    (.split 27 (.split 11 (.split 16 (.split 5 (.split 32 (.split 31 (.split 33 (.pack [(70,48),(51,20)])
    (.empty 69)) (.empty 68)) (.empty 4)) (.split 37 (.split 20 (.empty 49) (.split 21 (.empty 14)
    (.split 79 (.empty 54) (.empty 51)))) (.empty 9))) (.split 52 (.pack [(43,71),(38,20)]) (.empty 24)))
    (.empty 33)) (.split 83 (.empty 110) (.empty 55)))) (.empty 19))) (.empty 34)))

private theorem pass_quadratic_tail_97 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_97 (insert 10 (insert 15 (insert 13 (insert 1 ∅)))) (insert 7 (insert 2 (insert 0 ∅))) = true := by
  decide +kernel

private def cert_quadratic_tail_98 : Cert Face Quartet :=
  (.split 51 (.split 16 (.split 5 (.split 14 (.split 22 (.pack [(53,24),(36,18)]) (.split 68
    (.pack [(111,64),(117,69)]) (.empty 40))) (.split 23 (.split 3 (.split 18 (.split 19 (.empty 37)
    (.split 22 (.empty 53) (.empty 46))) (.split 39 (.empty 83) (.empty 11))) (.split 44 (.split 17
    (.pack [(42,24),(82,75),(52,25)]) (.split 26 (.empty 45) (.empty 44))) (.empty 16))) (.split 69
    (.split 68 (.empty 40) (.split 71 (.split 73 (.split 17 (.pack [(42,24),(112,66)]) (.empty 44))
    (.split 83 (.empty 110) (.empty 120))) (.split 80 (.split 17 (.pack [(42,24),(121,75)]) (.empty 44))
    (.empty 117)))) (.empty 41)))) (.split 37 (.split 14 (.split 22 (.pack [(53,24),(36,18)]) (.split 68
    (.pack [(111,64),(117,69)]) (.empty 40))) (.split 23 (.split 22 (.pack [(53,24),(46,18)]) (.split 25
    (.split 71 (.pack [(120,73),(114,66),(55,27)]) (.empty 43)) (.split 80 (.split 17
    (.pack [(42,24),(121,75)]) (.empty 44)) (.empty 52)))) (.split 69 (.split 68 (.empty 40) (.split 71
    (.split 73 (.split 17 (.pack [(42,24),(112,66)]) (.empty 44)) (.split 83 (.empty 110) (.empty 120)))
    (.split 80 (.split 17 (.pack [(42,24),(121,75)]) (.empty 44)) (.empty 117)))) (.empty 41)))) (.empty 9))
    ) (.split 20 (.split 25 (.split 26 (.empty 47) (.split 27 (.split 17 (.split 6 (.split 4 (.split 18
    (.empty 46) (.split 23 (.split 14 (.empty 40) (.split 24 (.empty 48) (.empty 42))) (.split 75
    (.empty 52) (.empty 47)))) (.empty 19)) (.split 38 (.split 36 (.split 4 (.split 5 (.split 41
    (.pack [(82,75),(52,23)]) (.empty 13)) (.split 48 (.empty 86) (.empty 20))) (.empty 8)) (.empty 79))
    (.empty 10))) (.empty 44)) (.split 83 (.empty 110) (.empty 55)))) (.split 71
    (.pack [(49,77),(120,73),(47,23)]) (.empty 43))) (.split 66 (.split 25 (.pack [(49,77),(55,27),(52,23)])
    (.split 71 (.split 73 (.pack [(116,79),(119,69)]) (.split 83 (.empty 110) (.empty 120))) (.empty 43)))
    (.empty 38)))) (.empty 23))

private theorem pass_quadratic_tail_98 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_98 (insert 15 (insert 13 (insert 1 ∅))) (insert 10 (insert 7 (insert 2 (insert 0 ∅)))) = true := by
  decide +kernel

private def cert_quadratic_tail_99 : Cert Face Quartet :=
  .split 10 cert_quadratic_tail_97 cert_quadratic_tail_98

private theorem pass_quadratic_tail_99 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_99 (insert 15 (insert 13 (insert 1 ∅))) (insert 7 (insert 2 (insert 0 ∅))) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_97, pass_quadratic_tail_98⟩

private def cert_quadratic_tail_100 : Cert Face Quartet :=
  .split 7 cert_quadratic_tail_96 cert_quadratic_tail_99

private theorem pass_quadratic_tail_100 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_100 (insert 15 (insert 13 (insert 1 ∅))) (insert 2 (insert 0 ∅)) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_96, pass_quadratic_tail_99⟩

private def cert_quadratic_tail_101 : Cert Face Quartet :=
  (.split 19 (.pack [(50,21),(46,18)]) (.split 65 (.split 34 (.split 35 (.split 36 (.split 38
    (.pack [(74,67),(114,66)]) (.empty 79)) (.empty 75)) (.split 64 (.empty 112) (.empty 71))) (.split 36
    (.split 38 (.split 35 (.split 3 (.split 18 (.empty 46) (.empty 11)) (.split 14 (.split 18 (.empty 46)
    (.split 64 (.empty 112) (.empty 36))) (.empty 7))) (.split 70 (.empty 114) (.empty 77))) (.empty 79))
    (.empty 72))) (.empty 37)))

private theorem pass_quadratic_tail_101 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_101 (insert 13 (insert 1 ∅)) (insert 15 (insert 2 (insert 0 ∅))) = true := by
  decide +kernel

private def cert_quadratic_tail_102 : Cert Face Quartet :=
  .split 15 cert_quadratic_tail_100 cert_quadratic_tail_101

private theorem pass_quadratic_tail_102 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_102 (insert 13 (insert 1 ∅)) (insert 2 (insert 0 ∅)) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_100, pass_quadratic_tail_101⟩

private def cert_quadratic_tail_103 : Cert Face Quartet :=
  (.split 3 (.split 18 (.split 31 (.split 33 (.split 4 (.split 6 (.pack [(46,19),(17,24)]) (.split 12
    (.split 15 (.split 19 (.empty 12) (.split 65 (.empty 46) (.empty 37))) (.split 36
    (.pack [(72,65),(46,19)]) (.empty 8))) (.empty 5))) (.split 10 (.split 22 (.empty 53) (.empty 15))
    (.empty 3))) (.empty 69)) (.empty 65)) (.split 39 (.empty 83) (.empty 11))) (.split 9 (.split 7
    (.empty 0) (.split 14 (.split 8 (.split 10 (.split 12 (.split 21 (.split 31 (.split 33 (.split 24
    (.split 17 (.split 29 (.split 6 (.empty 14) (.split 38 (.empty 74) (.empty 10))) (.empty 61))
    (.empty 42)) (.split 60 (.empty 48) (.empty 32))) (.empty 69)) (.empty 65)) (.split 57 (.empty 103)
    (.empty 29))) (.split 26 (.split 29 (.split 31 (.split 33 (.split 6 (.split 15 (.pack [(37,19),(40,22)])
    (.split 17 (.split 21 (.empty 14) (.split 67 (.empty 55) (.empty 39))) (.empty 44))) (.empty 5))
    (.empty 64)) (.empty 62)) (.empty 61)) (.empty 34))) (.split 19 (.pack [(30,22),(50,21)]) (.split 55
    (.empty 30) (.empty 27)))) (.split 18 (.split 31 (.split 33 (.split 4 (.split 6 (.split 15
    (.pack [(37,19),(40,22)]) (.split 36 (.pack [(72,65),(46,19)]) (.empty 8))) (.split 12
    (.pack [(46,19),(32,24)]) (.empty 5))) (.split 10 (.split 6 (.pack [(19,26),(46,19)]) (.split 12
    (.pack [(46,19),(32,24)]) (.empty 5))) (.empty 3))) (.empty 69)) (.empty 65)) (.split 54 (.empty 103)
    (.empty 26)))) (.split 50 (.split 8 (.split 10 (.split 12 (.split 21 (.split 31 (.split 33 (.split 24
    (.split 29 (.split 51 (.split 17 (.split 6 (.empty 14) (.split 38 (.empty 74) (.empty 10))) (.split 53
    (.empty 99) (.empty 25))) (.empty 95)) (.empty 61)) (.split 60 (.empty 48) (.empty 32))) (.empty 69))
    (.empty 65)) (.split 57 (.empty 103) (.empty 29))) (.split 26 (.split 29 (.split 31 (.split 33 (.split 6
    (.split 51 (.split 15 (.empty 23) (.split 17 (.pack [(39,21),(42,24)]) (.empty 44))) (.empty 95))
    (.empty 5)) (.empty 64)) (.empty 62)) (.empty 61)) (.empty 34))) (.split 19 (.pack [(30,22),(50,21)])
    (.split 55 (.empty 30) (.empty 27)))) (.split 18 (.pack [(46,19),(36,64)]) (.split 54 (.empty 103)
    (.empty 26)))) (.empty 22)))) (.empty 2)))

private theorem pass_quadratic_tail_103 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_103 (insert 30 (insert 28 (insert 34 (insert 1 ∅)))) (insert 13 (insert 2 (insert 0 ∅))) = true := by
  decide +kernel

private def cert_quadratic_tail_104 : Cert Face Quartet :=
  (.split 35 (.split 3 (.split 18 (.split 4 (.split 15 (.split 19 (.empty 12) (.split 65 (.empty 46)
    (.empty 37))) (.split 36 (.pack [(72,65),(46,19)]) (.empty 8))) (.split 22 (.empty 53) (.empty 15)))
    (.split 39 (.empty 83) (.empty 11))) (.split 14 (.split 7 (.empty 0) (.split 9 (.split 8 (.split 10
    (.split 12 (.split 21 (.split 24 (.split 17 (.split 36 (.empty 72) (.empty 75)) (.empty 42)) (.split 60
    (.empty 48) (.empty 32))) (.split 57 (.empty 103) (.empty 29))) (.split 26 (.split 36 (.empty 72)
    (.empty 75)) (.empty 34))) (.split 19 (.pack [(30,22),(50,21)]) (.split 55 (.empty 30) (.empty 27))))
    (.split 18 (.split 10 (.split 12 (.pack [(46,19),(32,24)]) (.split 26 (.empty 46) (.empty 34)))
    (.split 22 (.empty 53) (.empty 30))) (.split 54 (.empty 103) (.empty 26)))) (.split 50 (.split 31
    (.split 33 (.split 45 (.empty 83) (.split 60 (.empty 103) (.empty 67))) (.empty 69)) (.split 36
    (.split 40 (.empty 81) (.split 65 (.split 38 (.pack [(74,67),(114,66)]) (.empty 79)) (.empty 72)))
    (.split 51 (.split 43 (.empty 81) (.split 68 (.pack [(111,64),(117,69)]) (.empty 75))) (.empty 58))))
    (.empty 22)))) (.empty 7))) (.split 50 (.split 39 (.empty 83) (.split 64 (.pack [(111,65),(112,66)])
    (.empty 71))) (.empty 57)))

private theorem pass_quadratic_tail_104 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_104 (insert 28 (insert 34 (insert 1 ∅))) (insert 30 (insert 13 (insert 2 (insert 0 ∅)))) = true := by
  decide +kernel

private def cert_quadratic_tail_105 : Cert Face Quartet :=
  .split 30 cert_quadratic_tail_103 cert_quadratic_tail_104

private theorem pass_quadratic_tail_105 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_105 (insert 28 (insert 34 (insert 1 ∅))) (insert 13 (insert 2 (insert 0 ∅))) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_103, pass_quadratic_tail_104⟩

private def cert_quadratic_tail_106 : Cert Face Quartet :=
  (.split 8 (.split 9 (.split 7 (.split 10 (.split 15 (.split 19 (.pack [(50,21),(46,18)]) (.split 65
    (.split 12 (.pack [(29,21),(32,24)]) (.empty 34)) (.empty 37))) (.split 51 (.split 12 (.split 21
    (.split 31 (.split 36 (.pack [(72,65),(32,24)]) (.empty 58)) (.empty 62)) (.split 57 (.empty 103)
    (.empty 29))) (.split 26 (.split 17 (.split 53 (.empty 99) (.empty 25)) (.empty 44)) (.empty 34)))
    (.empty 23))) (.split 19 (.pack [(30,22),(50,21)]) (.split 55 (.empty 30) (.empty 27)))) (.split 14
    (.split 10 (.split 12 (.split 21 (.split 31 (.split 33 (.split 24 (.split 17 (.split 30 (.split 6
    (.empty 14) (.split 38 (.empty 74) (.empty 10))) (.empty 61)) (.empty 42)) (.split 60 (.empty 48)
    (.empty 32))) (.empty 69)) (.empty 62)) (.split 57 (.empty 103) (.empty 29))) (.split 26 (.split 30
    (.split 31 (.split 33 (.split 6 (.split 15 (.pack [(37,19),(40,22)]) (.split 17 (.split 21 (.empty 14)
    (.split 67 (.empty 55) (.empty 39))) (.empty 44))) (.empty 5)) (.empty 64)) (.empty 62)) (.empty 61))
    (.empty 34))) (.split 19 (.pack [(30,22),(50,21)]) (.split 55 (.empty 30) (.empty 27)))) (.split 50
    (.split 30 (.split 10 (.split 12 (.split 21 (.split 31 (.split 33 (.split 24 (.split 51 (.split 36
    (.empty 72) (.empty 58)) (.empty 95)) (.split 60 (.empty 48) (.empty 32))) (.empty 69)) (.empty 62))
    (.split 57 (.empty 103) (.empty 29))) (.split 26 (.split 31 (.split 33 (.split 6 (.split 51 (.split 36
    (.empty 72) (.empty 58)) (.empty 95)) (.empty 5)) (.empty 64)) (.empty 62)) (.empty 34))) (.split 19
    (.pack [(30,22),(50,21)]) (.split 55 (.empty 30) (.empty 27)))) (.split 35 (.split 3 (.empty 2)
    (.empty 7)) (.empty 57))) (.empty 22)))) (.split 18 (.split 31 (.split 33 (.split 4 (.split 6 (.split 15
    (.split 19 (.empty 12) (.split 65 (.empty 46) (.empty 37))) (.split 36 (.pack [(72,65),(46,19)])
    (.empty 8))) (.split 12 (.pack [(46,19),(29,21)]) (.empty 5))) (.split 10 (.split 6
    (.pack [(19,26),(46,19)]) (.split 12 (.pack [(46,19),(29,21)]) (.empty 5))) (.empty 3))) (.empty 69))
    (.empty 62)) (.split 54 (.empty 103) (.empty 26)))) (.empty 1))

private theorem pass_quadratic_tail_106 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_106 (insert 29 (insert 34 (insert 1 ∅))) (insert 28 (insert 13 (insert 2 (insert 0 ∅)))) = true := by
  decide +kernel

private def cert_quadratic_tail_107 : Cert Face Quartet :=
  (.split 49 (.split 35 (.split 3 (.split 18 (.split 4 (.split 15 (.split 19 (.empty 12) (.split 65
    (.empty 46) (.empty 37))) (.split 36 (.pack [(72,65),(46,19)]) (.empty 8))) (.split 22 (.empty 53)
    (.empty 15))) (.split 39 (.empty 83) (.empty 11))) (.split 14 (.split 30 (.split 9 (.split 39
    (.empty 83) (.split 54 (.empty 103) (.empty 61))) (.empty 2)) (.split 50 (.split 37 (.split 32
    (.split 41 (.split 66 (.split 44 (.split 71 (.empty 120) (.empty 114)) (.split 59
    (.pack [(114,71),(82,75)]) (.empty 66))) (.empty 73)) (.split 56 (.split 44 (.split 36 (.empty 72)
    (.empty 75)) (.split 59 (.split 36 (.empty 72) (.empty 75)) (.empty 66))) (.empty 63))) (.split 52
    (.split 7 (.split 36 (.split 40 (.empty 78) (.split 65 (.split 38 (.pack [(74,67),(78,71)]) (.empty 79))
    (.empty 72))) (.split 43 (.empty 81) (.split 68 (.pack [(111,64),(117,69)]) (.empty 75)))) (.split 11
    (.split 36 (.split 40 (.empty 78) (.split 65 (.split 38 (.pack [(74,67),(78,71)]) (.empty 79))
    (.empty 72))) (.split 43 (.empty 81) (.split 68 (.pack [(111,64),(117,69)]) (.empty 75)))) (.split 16
    (.split 17 (.split 21 (.split 6 (.pack [(14,42),(48,18)]) (.split 38 (.pack [(74,67),(48,18),(80,73)])
    (.empty 10))) (.split 67 (.pack [(115,65),(116,66)]) (.empty 39))) (.split 27 (.split 12 (.split 53
    (.split 57 (.empty 103) (.split 67 (.empty 115) (.empty 94))) (.empty 25)) (.split 63 (.split 56
    (.pack [(63,41),(109,59)]) (.split 79 (.empty 124) (.empty 106))) (.empty 35))) (.split 73 (.split 36
    (.pack [(72,65),(78,71),(119,69)]) (.split 68 (.empty 111) (.empty 75))) (.empty 45)))) (.empty 24))))
    (.empty 59))) (.split 41 (.split 5 (.split 32 (.split 44 (.split 69 (.pack [(117,71),(112,66)])
    (.empty 76)) (.split 59 (.split 36 (.empty 72) (.empty 75)) (.empty 66))) (.split 56 (.split 36
    (.empty 72) (.empty 75)) (.empty 63))) (.split 20 (.split 16 (.empty 9) (.split 66
    (.pack [(114,71),(82,75)]) (.empty 38))) (.empty 13))) (.split 66 (.split 65 (.split 36 (.split 38
    (.empty 74) (.empty 79)) (.empty 75)) (.split 71 (.split 73 (.pack [(116,79),(119,69)]) (.split 83
    (.empty 110) (.empty 120))) (.split 77 (.split 36 (.empty 72) (.empty 75)) (.empty 114)))) (.empty 73)))
    ) (.empty 57))) (.empty 7))) (.split 39 (.empty 83) (.split 64 (.pack [(111,65),(112,66)]) (.empty 71)))
    ) (.empty 56))

private theorem pass_quadratic_tail_107 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_107 (insert 34 (insert 1 ∅)) (insert 29 (insert 28 (insert 13 (insert 2 (insert 0 ∅))))) = true := by
  decide +kernel

private def cert_quadratic_tail_108 : Cert Face Quartet :=
  .split 29 cert_quadratic_tail_106 cert_quadratic_tail_107

private theorem pass_quadratic_tail_108 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_108 (insert 34 (insert 1 ∅)) (insert 28 (insert 13 (insert 2 (insert 0 ∅)))) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_106, pass_quadratic_tail_107⟩

private def cert_quadratic_tail_109 : Cert Face Quartet :=
  .split 28 cert_quadratic_tail_105 cert_quadratic_tail_108

private theorem pass_quadratic_tail_109 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_109 (insert 34 (insert 1 ∅)) (insert 13 (insert 2 (insert 0 ∅))) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_105, pass_quadratic_tail_108⟩

private def cert_quadratic_tail_110 : Cert Face Quartet :=
  (.empty 6)

private theorem pass_quadratic_tail_110 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_110 (insert 1 ∅) (insert 34 (insert 13 (insert 2 (insert 0 ∅)))) = true := by
  decide +kernel

private def cert_quadratic_tail_111 : Cert Face Quartet :=
  .split 34 cert_quadratic_tail_109 cert_quadratic_tail_110

private theorem pass_quadratic_tail_111 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_111 (insert 1 ∅) (insert 13 (insert 2 (insert 0 ∅))) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_109, pass_quadratic_tail_110⟩

private def cert_quadratic_tail_112 : Cert Face Quartet :=
  .split 13 cert_quadratic_tail_102 cert_quadratic_tail_111

private theorem pass_quadratic_tail_112 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_112 (insert 1 ∅) (insert 2 (insert 0 ∅)) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_102, pass_quadratic_tail_111⟩

private def cert_quadratic_tail_113 : Cert Face Quartet :=
  .split 2 cert_quadratic_tail_95 cert_quadratic_tail_112

private theorem pass_quadratic_tail_113 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_113 (insert 1 ∅) (insert 0 ∅) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_95, pass_quadratic_tail_112⟩

private def cert_quadratic_tail_114 : Cert Face Quartet :=
  (.split 9 (.split 10 (.split 15 (.split 4 (.split 31 (.split 33 (.split 6 (.split 17 (.split 12 (.split 21
    (.split 24 (.split 2 (.split 29 (.split 3 (.split 30 (.split 13 (.split 34 (.split 14 (.empty 40)
    (.split 35 (.split 36 (.empty 8) (.empty 75)) (.empty 7))) (.empty 6)) (.empty 37)) (.empty 2))
    (.empty 17)) (.empty 1)) (.empty 14)) (.split 60 (.empty 48) (.empty 32))) (.split 57 (.empty 103)
    (.empty 29))) (.split 53 (.split 26 (.empty 19) (.empty 34)) (.empty 25))) (.split 38 (.split 26
    (.empty 19) (.split 72 (.empty 118) (.empty 44))) (.empty 10))) (.split 12 (.split 21 (.split 24
    (.split 13 (.split 17 (.split 29 (.split 30 (.split 5 (.split 16 (.split 11
    (.pack [(35,27),(28,20),(31,23)]) (.split 52 (.split 25 (.empty 43) (.empty 33)) (.empty 24)))
    (.split 37 (.pack [(43,25),(45,27)]) (.empty 9))) (.split 25 (.empty 55) (.empty 18))) (.empty 61))
    (.empty 64)) (.empty 39)) (.empty 37)) (.split 60 (.empty 48) (.empty 32))) (.split 57 (.empty 103)
    (.empty 29))) (.empty 5))) (.empty 69)) (.empty 3)) (.split 36 (.split 12 (.split 21 (.split 24
    (.split 13 (.split 17 (.split 38 (.split 35 (.split 11 (.pack [(35,27),(28,20),(31,23)]) (.split 25
    (.empty 55) (.empty 33))) (.empty 77)) (.empty 79)) (.empty 39)) (.empty 37)) (.split 60 (.empty 48)
    (.empty 32))) (.split 57 (.empty 103) (.empty 29))) (.split 26 (.split 6 (.split 38 (.split 13
    (.split 35 (.split 25 (.pack [(49,20),(52,23)]) (.split 27 (.split 11 (.split 20 (.empty 49) (.split 56
    (.empty 31) (.empty 28))) (.empty 33)) (.split 83 (.empty 110) (.empty 55)))) (.split 70 (.empty 55)
    (.empty 77))) (.split 19 (.empty 46) (.empty 37))) (.empty 79)) (.empty 19)) (.empty 34))) (.empty 8)))
    (.split 51 (.split 12 (.split 21 (.split 24 (.split 11 (.pack [(35,27),(28,20),(31,23)]) (.split 25
    (.empty 55) (.empty 33))) (.split 60 (.empty 48) (.empty 32))) (.split 57 (.empty 103) (.empty 29)))
    (.split 26 (.split 17 (.split 53 (.empty 99) (.empty 25)) (.empty 44)) (.empty 34))) (.empty 23)))
    (.split 19 (.pack [(30,22),(50,21)]) (.split 55 (.empty 30) (.empty 27)))) (.split 18 (.split 10
    (.split 15 (.split 4 (.split 31 (.split 33 (.split 6 (.split 17 (.split 12 (.pack [(46,19),(29,21)])
    (.split 53 (.pack [(34,26),(46,19)]) (.empty 25))) (.split 38 (.pack [(44,26),(46,19)]) (.empty 10)))
    (.split 12 (.pack [(46,19),(29,21)]) (.empty 5))) (.empty 69)) (.empty 3)) (.split 36 (.split 12
    (.pack [(46,19),(29,21)]) (.split 26 (.empty 46) (.empty 34))) (.empty 8))) (.split 51 (.split 12
    (.pack [(46,19),(29,21)]) (.split 26 (.empty 46) (.empty 34))) (.empty 23))) (.split 19 (.empty 50)
    (.empty 27))) (.split 54 (.empty 103) (.empty 26))))

private theorem pass_quadratic_tail_114 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_114 (insert 8 (insert 7 ∅)) (insert 1 (insert 0 ∅)) = true := by
  decide +kernel

private def cert_quadratic_tail_115 : Cert Face Quartet :=
  (.split 5 (.split 16 (.split 11 (.split 32 (.split 14 (.split 22 (.pack [(53,24),(36,18)]) (.split 68
    (.pack [(111,64),(117,69)]) (.empty 40))) (.split 23 (.split 3 (.split 35 (.split 9 (.split 30
    (.split 18 (.split 31 (.split 33 (.pack [(46,19),(70,48)]) (.empty 69)) (.empty 65)) (.split 54
    (.empty 103) (.empty 26))) (.empty 2)) (.split 59 (.split 17 (.pack [(42,24),(102,75),(52,25)])
    (.split 26 (.empty 45) (.empty 44))) (.empty 31))) (.empty 7)) (.split 44 (.split 9
    (.pack [(26,18),(82,75),(52,25)]) (.split 59 (.pack [(82,75),(52,25)]) (.empty 31))) (.empty 16)))
    (.split 69 (.split 68 (.empty 40) (.split 71 (.split 73 (.split 17 (.pack [(42,24),(112,66)])
    (.empty 44)) (.split 83 (.empty 110) (.empty 120))) (.split 80 (.split 17 (.pack [(42,24),(121,75)])
    (.empty 44)) (.empty 117)))) (.empty 41)))) (.empty 4)) (.split 52 (.split 14 (.split 22
    (.pack [(53,24),(36,18)]) (.split 68 (.pack [(111,64),(117,69)]) (.empty 40))) (.split 23 (.split 3
    (.split 35 (.split 22 (.pack [(53,24),(46,18)]) (.split 25 (.split 71
    (.pack [(120,73),(114,66),(55,27)]) (.empty 43)) (.split 80 (.split 17 (.pack [(42,24),(121,75)])
    (.empty 44)) (.empty 52)))) (.empty 7)) (.split 44 (.split 17 (.pack [(42,24),(82,75),(52,25)])
    (.split 26 (.empty 45) (.empty 44))) (.empty 16))) (.split 69 (.split 68 (.empty 40) (.split 71
    (.split 73 (.split 17 (.pack [(42,24),(112,66)]) (.empty 44)) (.split 83 (.empty 110) (.empty 120)))
    (.split 80 (.split 17 (.pack [(42,24),(121,75)]) (.empty 44)) (.empty 117)))) (.empty 41)))) (.empty 24)
    )) (.split 37 (.split 25 (.split 20 (.split 2 (.split 34 (.split 26 (.empty 47) (.split 27 (.split 17
    (.split 3 (.split 23 (.split 14 (.empty 40) (.split 35 (.split 24 (.empty 48) (.empty 42)) (.empty 7)))
    (.split 44 (.empty 52) (.empty 16))) (.split 18 (.empty 46) (.empty 11))) (.empty 44)) (.split 83
    (.empty 110) (.empty 55)))) (.empty 6)) (.split 41 (.pack [(82,75),(55,27),(52,23)]) (.empty 13)))
    (.split 66 (.pack [(49,77),(55,27),(52,23)]) (.empty 38))) (.split 71 (.split 20
    (.pack [(49,77),(120,73),(47,23)]) (.split 66 (.split 73 (.pack [(116,79),(119,69)]) (.split 83
    (.empty 110) (.empty 120))) (.empty 38))) (.empty 43))) (.empty 9))) (.split 25 (.split 26
    (.pack [(49,20),(52,23)]) (.split 27 (.split 17 (.split 6 (.split 12 (.split 33 (.split 19 (.empty 37)
    (.split 20 (.split 29 (.split 2 (.pack [(14,21),(13,41)]) (.empty 1)) (.empty 64)) (.split 77
    (.empty 51) (.empty 49)))) (.empty 5)) (.split 53 (.split 11 (.split 10 (.empty 34) (.split 61
    (.empty 104) (.empty 33))) (.split 63 (.pack [(106,56),(109,59)]) (.empty 35))) (.empty 25))) (.split 48
    (.empty 90) (.empty 20))) (.empty 44)) (.split 83 (.pack [(110,63),(120,73)]) (.empty 55)))) (.split 46
    (.pack [(90,48),(84,41),(87,44)]) (.empty 18))))

private theorem pass_quadratic_tail_115 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_115 (insert 4 (insert 15 (insert 13 (insert 7 ∅)))) (insert 8 (insert 1 (insert 0 ∅))) = true := by
  decide +kernel

private def cert_quadratic_tail_116 : Cert Face Quartet :=
  (.split 36 (.split 38 (.split 6 (.split 26 (.split 35 (.split 25 (.pack [(49,20),(52,23)]) (.split 27
    (.split 16 (.split 11 (.split 20 (.empty 28) (.split 21 (.empty 48) (.split 79 (.empty 54) (.empty 51)))
    ) (.split 52 (.split 12 (.split 33 (.split 10 (.empty 33) (.empty 34)) (.empty 5)) (.split 63
    (.empty 51) (.empty 35))) (.empty 24))) (.split 71 (.empty 38) (.empty 43))) (.split 83 (.empty 110)
    (.empty 55)))) (.split 70 (.empty 55) (.empty 77))) (.empty 19)) (.split 17 (.split 12 (.split 16
    (.split 11 (.split 27 (.split 5 (.split 32 (.split 20 (.pack [(28,56),(49,25),(38,66),(47,23)])
    (.split 21 (.empty 29) (.split 79 (.pack [(124,77),(86,41)]) (.empty 51)))) (.empty 4)) (.split 48
    (.pack [(90,46),(86,41)]) (.empty 20))) (.split 63 (.split 56 (.split 59 (.split 14 (.empty 36)
    (.empty 42)) (.split 82 (.empty 89) (.empty 109))) (.split 57 (.empty 103) (.split 79
    (.pack [(124,77),(86,41)]) (.empty 106)))) (.empty 35))) (.split 52 (.split 14 (.split 22
    (.pack [(53,24),(36,18)]) (.split 68 (.pack [(111,64),(117,69)]) (.empty 40))) (.split 23 (.split 24
    (.pack [(48,18),(52,25),(54,27)]) (.split 70 (.split 50 (.split 9 (.empty 32) (.empty 22)) (.split 53
    (.pack [(52,25),(100,73),(96,69)]) (.empty 97))) (.empty 42))) (.split 69 (.split 24
    (.pack [(117,71),(48,18),(112,66)]) (.split 70 (.pack [(117,71),(119,73)]) (.empty 42))) (.empty 41))))
    (.empty 24))) (.split 20 (.split 25 (.split 27 (.split 5 (.pack [(18,46),(47,23)]) (.split 48
    (.empty 86) (.empty 20))) (.split 73 (.pack [(55,83),(119,69)]) (.empty 45))) (.split 71
    (.pack [(49,77),(120,73),(47,23)]) (.empty 43))) (.split 66 (.split 25 (.pack [(49,77),(45,27),(52,23)])
    (.split 71 (.split 73 (.pack [(116,79),(119,69)]) (.split 83 (.empty 45) (.empty 120))) (.empty 43)))
    (.empty 38)))) (.split 53 (.split 16 (.split 11 (.split 14 (.split 22 (.pack [(53,24),(36,18)])
    (.split 68 (.pack [(111,64),(117,69)]) (.empty 40))) (.split 23 (.split 24
    (.pack [(48,18),(52,25),(54,27)]) (.split 70 (.split 9 (.split 18 (.empty 46) (.empty 26)) (.split 59
    (.pack [(102,75),(52,25)]) (.empty 31))) (.empty 42))) (.split 69 (.split 24
    (.pack [(117,71),(48,18),(112,66)]) (.split 70 (.pack [(117,71),(119,73)]) (.empty 42))) (.empty 41))))
    (.split 52 (.split 63 (.split 56 (.split 20 (.pack [(109,59),(49,25)]) (.empty 28)) (.split 57
    (.empty 29) (.split 79 (.pack [(124,77),(86,41)]) (.empty 106)))) (.split 73 (.split 71 (.split 35
    (.split 50 (.split 9 (.pack [(26,18),(114,66),(119,69)]) (.split 14 (.pack [(40,22),(36,18)])
    (.empty 22))) (.split 70 (.empty 77) (.empty 97))) (.split 70 (.empty 114) (.empty 77))) (.split 72
    (.empty 79) (.split 83 (.empty 110) (.empty 120)))) (.empty 100))) (.empty 24))) (.split 20 (.split 25
    (.split 27 (.split 5 (.pack [(18,46),(47,23)]) (.split 48 (.empty 86) (.empty 20))) (.split 73
    (.pack [(55,83),(119,69)]) (.empty 45))) (.split 71 (.pack [(49,77),(120,73),(47,23)]) (.empty 43)))
    (.split 66 (.split 25 (.pack [(49,77),(45,27),(52,23)]) (.split 71 (.split 73
    (.pack [(116,79),(119,69)]) (.split 83 (.empty 45) (.empty 120))) (.empty 43))) (.empty 38))))
    (.empty 25))) (.empty 10))) (.split 72 (.empty 118) (.empty 79))) (.empty 8))

private theorem pass_quadratic_tail_116 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_116 (insert 15 (insert 13 (insert 7 ∅))) (insert 4 (insert 8 (insert 1 (insert 0 ∅)))) = true := by
  decide +kernel

private def cert_quadratic_tail_117 : Cert Face Quartet :=
  .split 4 cert_quadratic_tail_115 cert_quadratic_tail_116

private theorem pass_quadratic_tail_117 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_117 (insert 15 (insert 13 (insert 7 ∅))) (insert 8 (insert 1 (insert 0 ∅))) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_115, pass_quadratic_tail_116⟩

private def cert_quadratic_tail_118 : Cert Face Quartet :=
  (.split 19 (.pack [(50,21),(46,18)]) (.split 65 (.split 34 (.split 2 (.split 4 (.split 3 (.split 14
    (.split 18 (.empty 11) (.split 64 (.empty 112) (.empty 36))) (.split 35 (.split 36 (.split 38
    (.pack [(74,67),(114,66)]) (.empty 79)) (.empty 75)) (.empty 7))) (.split 18 (.empty 46) (.empty 11)))
    (.empty 12)) (.empty 6)) (.split 36 (.split 4 (.split 38 (.split 6 (.split 35 (.split 49 (.split 28
    (.split 50 (.split 51 (.split 9 (.split 18 (.empty 46) (.empty 26)) (.split 14 (.split 18 (.empty 46)
    (.split 64 (.empty 91) (.empty 36))) (.empty 22))) (.empty 95)) (.split 64 (.empty 112) (.empty 91)))
    (.split 29 (.split 2 (.empty 6) (.empty 1)) (.empty 56))) (.split 51 (.split 28 (.split 66 (.split 5
    (.split 27 (.pack [(51,20),(54,23)]) (.split 48 (.empty 86) (.empty 20))) (.split 25 (.empty 49)
    (.empty 18))) (.split 71 (.split 73 (.empty 119) (.empty 120)) (.split 77 (.empty 121) (.empty 114))))
    (.split 31 (.split 33 (.split 29 (.split 2 (.empty 6) (.empty 1)) (.empty 64)) (.empty 69)) (.empty 58))
    ) (.empty 92))) (.split 70 (.empty 114) (.empty 77))) (.split 17 (.split 12 (.split 35 (.split 49
    (.split 28 (.split 50 (.split 51 (.split 9 (.pack [(32,24),(26,18)]) (.split 14 (.split 18 (.empty 46)
    (.split 64 (.empty 91) (.empty 36))) (.empty 22))) (.empty 95)) (.split 64 (.empty 112) (.empty 91)))
    (.split 29 (.split 2 (.empty 6) (.empty 1)) (.empty 56))) (.split 51 (.split 28 (.split 66 (.split 5
    (.split 16 (.split 11 (.split 32 (.split 31 (.empty 58) (.empty 68)) (.empty 4)) (.split 52 (.split 71
    (.empty 43) (.empty 98)) (.empty 24))) (.split 37 (.pack [(78,71),(80,73)]) (.empty 9))) (.split 25
    (.empty 49) (.empty 18))) (.split 71 (.split 73 (.empty 119) (.empty 120)) (.split 77 (.empty 121)
    (.empty 114)))) (.split 31 (.split 33 (.split 29 (.split 2 (.empty 6) (.empty 1)) (.empty 64))
    (.empty 69)) (.empty 58))) (.empty 92))) (.split 70 (.empty 114) (.empty 77))) (.split 53 (.split 35
    (.split 49 (.pack [(94,67),(114,66)]) (.split 51 (.empty 99) (.empty 92))) (.split 70 (.empty 114)
    (.empty 77))) (.empty 25))) (.empty 10))) (.empty 79)) (.empty 8)) (.empty 72))) (.empty 37)))

private theorem pass_quadratic_tail_118 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_118 (insert 13 (insert 7 ∅)) (insert 15 (insert 8 (insert 1 (insert 0 ∅)))) = true := by
  decide +kernel

private def cert_quadratic_tail_119 : Cert Face Quartet :=
  .split 15 cert_quadratic_tail_117 cert_quadratic_tail_118

private theorem pass_quadratic_tail_119 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_119 (insert 13 (insert 7 ∅)) (insert 8 (insert 1 (insert 0 ∅))) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_117, pass_quadratic_tail_118⟩

private def cert_quadratic_tail_120 : Cert Face Quartet :=
  (.split 2 (.split 4 (.split 5 (.split 20 (.split 23 (.split 31 (.split 33 (.split 6
    (.pack [(14,21),(17,24),(49,25)]) (.split 12 (.split 16 (.split 11 (.split 56
    (.pack [(102,75),(49,25),(35,27)]) (.empty 28)) (.split 52 (.split 38 (.split 17 (.split 21 (.empty 14)
    (.split 67 (.empty 115) (.empty 39))) (.empty 10)) (.split 53 (.pack [(94,67),(49,25),(100,73)])
    (.empty 60))) (.empty 24))) (.split 37 (.split 66 (.pack [(114,71),(52,25),(41,69)]) (.empty 38))
    (.empty 9))) (.empty 5))) (.empty 69)) (.empty 65)) (.split 44 (.split 31 (.split 33 (.split 18
    (.empty 11) (.split 75 (.pack [(121,77),(102,56)]) (.empty 47))) (.empty 69)) (.empty 65)) (.empty 16)))
    (.split 41 (.split 31 (.split 33 (.split 23 (.split 18 (.empty 11) (.split 75
    (.pack [(121,77),(102,56)]) (.empty 47))) (.split 44 (.split 29 (.split 6 (.pack [(14,21),(17,24)])
    (.split 12 (.split 16 (.split 11 (.split 32 (.split 48 (.empty 90) (.split 63 (.empty 106) (.empty 70)))
    (.empty 4)) (.split 52 (.split 38 (.split 17 (.split 36 (.split 21 (.empty 14) (.split 67 (.empty 115)
    (.empty 39))) (.empty 79)) (.empty 10)) (.split 53 (.pack [(94,67),(100,73)]) (.empty 60))) (.empty 24))
    ) (.split 37 (.split 38 (.split 17 (.pack [(39,21),(80,73)]) (.empty 10)) (.split 53 (.split 67
    (.empty 115) (.empty 94)) (.empty 60))) (.empty 9))) (.empty 5))) (.empty 64)) (.empty 16))) (.empty 69)
    ) (.empty 65)) (.empty 13))) (.split 25 (.split 31 (.split 33 (.split 6
    (.pack [(14,21),(17,24),(55,27)]) (.split 12 (.split 38 (.split 17 (.split 21 (.empty 14) (.split 67
    (.empty 115) (.empty 39))) (.empty 10)) (.split 53 (.pack [(94,67),(55,27),(49,20),(52,23)]) (.empty 60)
    )) (.empty 5))) (.empty 69)) (.empty 65)) (.split 46 (.pack [(90,48),(84,41),(87,44)]) (.empty 18))))
    (.split 19 (.pack [(15,22),(50,21)]) (.split 40 (.empty 15) (.empty 12)))) (.split 18 (.split 31
    (.split 33 (.split 4 (.split 6 (.pack [(46,19),(17,24)]) (.split 12 (.split 38 (.split 17
    (.pack [(46,19),(39,21)]) (.empty 10)) (.split 53 (.pack [(46,19),(94,67)]) (.empty 60))) (.empty 5)))
    (.split 10 (.split 22 (.empty 53) (.empty 15)) (.empty 3))) (.empty 69)) (.empty 65)) (.split 39
    (.empty 83) (.empty 11))))

private theorem pass_quadratic_tail_120 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_120 (insert 14 (insert 3 (insert 30 (insert 28 (insert 49 (insert 7 ∅)))))) (insert 13 (insert 8 (insert 1 (insert 0 ∅)))) = true := by
  decide +kernel

private def cert_quadratic_tail_121 : Cert Face Quartet :=
  (.split 35 (.split 2 (.split 4 (.split 5 (.split 20 (.split 23 (.split 31 (.split 33 (.split 6
    (.pack [(14,21),(17,24),(49,25)]) (.split 12 (.split 16 (.split 11 (.split 56
    (.pack [(102,75),(49,25),(35,27)]) (.empty 28)) (.split 52 (.split 38 (.split 17
    (.pack [(39,21),(42,24),(49,25)]) (.empty 10)) (.split 53 (.pack [(94,67),(49,25),(100,73)]) (.empty 60)
    )) (.empty 24))) (.split 37 (.split 66 (.split 29 (.split 38 (.pack [(114,71),(52,25),(80,73)])
    (.split 53 (.pack [(94,67),(114,71)]) (.empty 60))) (.empty 64)) (.empty 38)) (.empty 9))) (.empty 5)))
    (.empty 69)) (.empty 65)) (.split 44 (.split 31 (.split 33 (.split 18 (.empty 11) (.split 75
    (.pack [(121,77),(102,56)]) (.empty 47))) (.empty 69)) (.empty 65)) (.empty 16))) (.split 41 (.split 31
    (.split 33 (.split 23 (.split 18 (.empty 11) (.split 75 (.pack [(121,77),(102,56)]) (.empty 47)))
    (.split 44 (.split 29 (.split 36 (.split 38 (.split 6 (.pack [(14,21),(17,24)]) (.split 12 (.split 17
    (.pack [(39,21),(42,24)]) (.empty 10)) (.empty 5))) (.empty 79)) (.empty 75)) (.empty 64)) (.empty 16)))
    (.empty 69)) (.empty 65)) (.empty 13))) (.split 25 (.split 31 (.split 33 (.split 6
    (.pack [(14,21),(17,24),(55,27)]) (.split 12 (.split 38 (.split 17 (.pack [(39,21),(42,24),(55,27)])
    (.empty 10)) (.split 53 (.pack [(94,67),(55,27),(49,20),(52,23)]) (.empty 60))) (.empty 5))) (.empty 69)
    ) (.empty 65)) (.split 46 (.pack [(90,48),(84,41),(87,44)]) (.empty 18)))) (.split 19
    (.pack [(15,22),(50,21)]) (.split 40 (.empty 15) (.empty 12)))) (.split 18 (.pack [(46,19),(36,64)])
    (.split 39 (.empty 83) (.empty 11)))) (.empty 7))

private theorem pass_quadratic_tail_121 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_121 (insert 3 (insert 30 (insert 28 (insert 49 (insert 7 ∅))))) (insert 14 (insert 13 (insert 8 (insert 1 (insert 0 ∅))))) = true := by
  decide +kernel

private def cert_quadratic_tail_122 : Cert Face Quartet :=
  .split 14 cert_quadratic_tail_120 cert_quadratic_tail_121

private theorem pass_quadratic_tail_122 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_122 (insert 3 (insert 30 (insert 28 (insert 49 (insert 7 ∅))))) (insert 13 (insert 8 (insert 1 (insert 0 ∅)))) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_120, pass_quadratic_tail_121⟩

private def cert_quadratic_tail_123 : Cert Face Quartet :=
  (.split 9 (.split 18 (.split 31 (.split 33 (.split 4 (.split 6 (.split 17 (.pack [(46,19),(39,21)])
    (.split 38 (.split 10 (.split 15 (.pack [(44,26),(37,19)]) (.split 51 (.pack [(92,65),(46,19)])
    (.empty 23))) (.split 22 (.empty 15) (.empty 30))) (.empty 10))) (.split 12 (.pack [(46,19),(32,24)])
    (.empty 5))) (.split 10 (.split 6 (.pack [(19,26),(46,19)]) (.split 12 (.pack [(46,19),(32,24)])
    (.empty 5))) (.empty 3))) (.empty 69)) (.empty 65)) (.split 54 (.empty 103) (.empty 26))) (.empty 2))

private theorem pass_quadratic_tail_123 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_123 (insert 30 (insert 28 (insert 49 (insert 7 ∅)))) (insert 3 (insert 13 (insert 8 (insert 1 (insert 0 ∅))))) = true := by
  decide +kernel

private def cert_quadratic_tail_124 : Cert Face Quartet :=
  .split 3 cert_quadratic_tail_122 cert_quadratic_tail_123

private theorem pass_quadratic_tail_124 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_124 (insert 30 (insert 28 (insert 49 (insert 7 ∅)))) (insert 13 (insert 8 (insert 1 (insert 0 ∅)))) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_122, pass_quadratic_tail_123⟩

private def cert_quadratic_tail_125 : Cert Face Quartet :=
  (.split 35 (.split 31 (.split 33 (.split 45 (.empty 83) (.split 60 (.empty 103) (.empty 67))) (.empty 69))
    (.split 36 (.split 4 (.split 38 (.split 6 (.split 5 (.split 27 (.split 16 (.split 11 (.split 32
    (.pack [(68,46),(66,44),(51,20),(54,23)]) (.empty 4)) (.split 52 (.split 12 (.split 33
    (.pack [(67,45),(51,20),(54,23)]) (.empty 5)) (.split 63 (.split 56 (.pack [(109,59),(93,66)])
    (.split 79 (.empty 124) (.empty 106))) (.empty 35))) (.empty 24))) (.split 37 (.split 46
    (.pack [(90,48),(84,41)]) (.split 71 (.pack [(80,73),(114,66),(51,20),(54,23)]) (.empty 78))) (.empty 9)
    )) (.split 48 (.pack [(90,46),(86,41),(89,44)]) (.empty 20))) (.split 25 (.split 26 (.empty 19)
    (.split 27 (.split 19 (.empty 46) (.split 20 (.split 16 (.split 11 (.split 56 (.pack [(102,75),(52,23)])
    (.empty 28)) (.split 52 (.split 12 (.split 33 (.empty 67) (.empty 5)) (.split 63 (.empty 106)
    (.empty 35))) (.empty 24))) (.split 66 (.pack [(114,71),(47,23)]) (.empty 38))) (.split 77 (.empty 51)
    (.empty 49)))) (.split 83 (.pack [(110,63),(120,73)]) (.empty 55)))) (.split 46
    (.pack [(90,48),(84,41),(87,44)]) (.empty 18)))) (.split 17 (.split 21 (.split 12
    (.pack [(29,57),(48,18)]) (.split 53 (.split 33 (.empty 5) (.empty 60)) (.empty 25))) (.split 67
    (.pack [(115,65),(116,66)]) (.empty 39))) (.empty 10))) (.split 72 (.empty 118) (.empty 79))) (.split 15
    (.split 19 (.pack [(50,21),(46,18)]) (.split 65 (.split 17 (.split 38 (.split 21 (.empty 48) (.split 67
    (.empty 114) (.empty 39))) (.empty 79)) (.empty 44)) (.empty 37))) (.empty 8))) (.split 51
    (.pack [(75,68),(92,65)]) (.empty 58)))) (.split 50 (.split 9 (.split 18 (.split 10 (.split 15
    (.split 19 (.empty 27) (.split 65 (.empty 46) (.empty 37))) (.split 51 (.pack [(92,65),(46,19)])
    (.empty 23))) (.split 22 (.empty 53) (.empty 30))) (.split 54 (.empty 103) (.empty 26))) (.split 14
    (.split 3 (.split 2 (.split 4 (.split 5 (.split 20 (.split 23 (.split 16 (.split 11 (.split 56
    (.split 59 (.split 25 (.empty 55) (.empty 49)) (.empty 31)) (.empty 28)) (.split 52 (.split 51
    (.pack [(92,65),(98,71)]) (.split 68 (.empty 49) (.empty 95))) (.empty 24))) (.split 37 (.split 66
    (.pack [(114,71),(52,25),(41,69)]) (.empty 38)) (.empty 9))) (.split 44 (.split 18 (.empty 11)
    (.split 75 (.pack [(121,77),(102,56)]) (.empty 47))) (.empty 16))) (.split 41 (.split 23 (.split 18
    (.empty 11) (.split 75 (.pack [(121,77),(102,56)]) (.empty 47))) (.split 44 (.split 51 (.empty 92)
    (.empty 95)) (.empty 16))) (.empty 13))) (.split 25 (.split 51 (.pack [(92,65),(55,27),(49,20)])
    (.split 68 (.empty 111) (.empty 95))) (.split 46 (.pack [(90,48),(84,41),(87,44)]) (.empty 18))))
    (.split 19 (.pack [(15,22),(50,21)]) (.split 40 (.empty 15) (.empty 12)))) (.split 18 (.split 4
    (.split 51 (.pack [(92,65),(46,19)]) (.split 68 (.empty 46) (.empty 95))) (.split 22 (.empty 53)
    (.empty 15))) (.split 39 (.empty 83) (.empty 11)))) (.empty 7)) (.empty 22))) (.empty 57)))

private theorem pass_quadratic_tail_125 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_125 (insert 28 (insert 49 (insert 7 ∅))) (insert 30 (insert 13 (insert 8 (insert 1 (insert 0 ∅))))) = true := by
  decide +kernel

private def cert_quadratic_tail_126 : Cert Face Quartet :=
  .split 30 cert_quadratic_tail_124 cert_quadratic_tail_125

private theorem pass_quadratic_tail_126 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_126 (insert 28 (insert 49 (insert 7 ∅))) (insert 13 (insert 8 (insert 1 (insert 0 ∅)))) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_124, pass_quadratic_tail_125⟩

private def cert_quadratic_tail_127 : Cert Face Quartet :=
  (.split 2 (.split 3 (.split 14 (.split 4 (.split 5 (.split 20 (.split 23 (.split 31 (.split 33 (.split 6
    (.pack [(14,21),(17,24),(49,25)]) (.split 12 (.split 16 (.split 11 (.split 56
    (.pack [(102,75),(49,25),(35,27)]) (.empty 28)) (.split 52 (.split 32 (.split 48
    (.pack [(90,46),(86,41)]) (.split 63 (.pack [(106,56),(109,59)]) (.empty 70))) (.split 37 (.empty 9)
    (.empty 59))) (.empty 24))) (.split 37 (.split 66 (.pack [(114,71),(52,25),(41,69)]) (.empty 38))
    (.empty 9))) (.empty 5))) (.empty 69)) (.empty 62)) (.split 44 (.split 31 (.split 33 (.split 18
    (.empty 11) (.split 75 (.pack [(121,77),(102,56)]) (.empty 47))) (.empty 69)) (.empty 62)) (.empty 16)))
    (.split 41 (.split 31 (.split 33 (.split 23 (.split 18 (.empty 11) (.split 75
    (.pack [(121,77),(102,56)]) (.empty 47))) (.split 44 (.split 30 (.split 6 (.pack [(14,21),(17,24)])
    (.split 12 (.split 16 (.split 11 (.split 32 (.split 48 (.empty 90) (.split 63 (.empty 106) (.empty 70)))
    (.empty 4)) (.split 52 (.split 35 (.empty 7) (.split 50 (.split 51 (.empty 92) (.empty 95)) (.empty 57))
    ) (.empty 24))) (.split 37 (.split 35 (.empty 7) (.split 50 (.split 51 (.empty 92) (.empty 95))
    (.empty 57))) (.empty 9))) (.empty 5))) (.empty 67)) (.empty 16))) (.empty 69)) (.empty 62)) (.empty 13)
    )) (.split 25 (.split 31 (.split 33 (.split 6 (.pack [(14,21),(17,24),(55,27)]) (.split 12 (.split 26
    (.pack [(49,20),(52,23)]) (.split 27 (.split 48 (.empty 90) (.empty 20)) (.split 83
    (.pack [(110,63),(120,73)]) (.empty 55)))) (.empty 5))) (.empty 69)) (.empty 62)) (.split 46
    (.pack [(90,48),(84,41),(87,44)]) (.empty 18)))) (.split 19 (.pack [(15,22),(50,21)]) (.split 40
    (.empty 15) (.empty 12)))) (.split 35 (.split 30 (.split 4 (.split 5 (.split 20 (.split 23 (.split 31
    (.split 33 (.split 6 (.pack [(14,21),(17,24),(49,25)]) (.split 12 (.split 16 (.split 11 (.split 56
    (.pack [(102,75),(49,25),(35,27)]) (.empty 28)) (.split 52 (.split 32 (.split 48
    (.pack [(90,46),(86,41)]) (.split 63 (.pack [(106,56),(109,59)]) (.empty 70))) (.split 37 (.empty 9)
    (.empty 59))) (.empty 24))) (.split 37 (.split 66 (.split 32 (.pack [(70,48),(114,71),(52,25)])
    (.split 52 (.pack [(114,71),(63,41),(66,44)]) (.empty 59))) (.empty 38)) (.empty 9))) (.empty 5)))
    (.empty 69)) (.empty 62)) (.split 44 (.split 31 (.split 33 (.split 18 (.empty 11) (.split 75
    (.pack [(121,77),(102,56)]) (.empty 47))) (.empty 69)) (.empty 62)) (.empty 16))) (.split 41 (.split 31
    (.split 33 (.split 23 (.split 18 (.empty 11) (.split 75 (.pack [(121,77),(102,56)]) (.empty 47)))
    (.split 44 (.split 36 (.split 51 (.empty 92) (.empty 58)) (.empty 75)) (.empty 16))) (.empty 69))
    (.empty 62)) (.empty 13))) (.split 25 (.split 31 (.split 33 (.split 6 (.pack [(14,21),(17,24),(55,27)])
    (.split 12 (.split 36 (.split 51 (.pack [(92,65),(55,27),(49,20)]) (.empty 58)) (.split 68 (.empty 111)
    (.empty 75))) (.empty 5))) (.empty 69)) (.empty 62)) (.split 46 (.pack [(90,48),(84,41),(87,44)])
    (.empty 18)))) (.split 19 (.pack [(15,22),(50,21)]) (.split 40 (.empty 15) (.empty 12)))) (.split 50
    (.split 9 (.empty 2) (.empty 22)) (.empty 57))) (.empty 7))) (.split 18 (.split 31 (.split 33 (.split 4
    (.split 6 (.pack [(46,19),(14,21)]) (.split 12 (.split 14 (.split 35 (.split 30 (.split 9
    (.pack [(46,19),(32,24)]) (.empty 2)) (.split 50 (.pack [(67,45),(61,39)]) (.empty 57))) (.empty 7))
    (.split 64 (.empty 46) (.empty 36))) (.empty 5))) (.split 10 (.split 19 (.empty 27) (.empty 12))
    (.empty 3))) (.empty 69)) (.empty 62)) (.split 39 (.empty 83) (.empty 11)))) (.empty 1))

private theorem pass_quadratic_tail_127 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_127 (insert 29 (insert 49 (insert 7 ∅))) (insert 28 (insert 13 (insert 8 (insert 1 (insert 0 ∅))))) = true := by
  decide +kernel

private def cert_quadratic_tail_128 : Cert Face Quartet :=
  (.split 34 (.split 35 (.split 30 (.split 39 (.empty 83) (.split 54 (.empty 103) (.empty 61))) (.split 50
    (.split 9 (.split 18 (.split 10 (.split 15 (.split 19 (.empty 27) (.split 65 (.empty 46) (.empty 37)))
    (.split 51 (.pack [(92,65),(46,19)]) (.empty 23))) (.split 22 (.empty 53) (.empty 30))) (.split 54
    (.empty 103) (.empty 26))) (.split 14 (.split 37 (.split 5 (.split 32 (.split 41 (.split 66 (.split 44
    (.split 71 (.empty 120) (.empty 114)) (.split 59 (.pack [(114,71),(82,75)]) (.empty 66))) (.empty 73))
    (.split 56 (.split 44 (.split 36 (.empty 72) (.empty 75)) (.split 59 (.split 36 (.empty 72) (.empty 75))
    (.empty 66))) (.empty 63))) (.split 52 (.split 36 (.split 40 (.empty 78) (.split 65 (.split 38
    (.pack [(74,67),(78,71)]) (.empty 79)) (.empty 72))) (.split 43 (.empty 81) (.split 68
    (.pack [(111,64),(117,69)]) (.empty 75)))) (.empty 59))) (.split 16 (.split 11 (.split 32 (.split 41
    (.split 66 (.pack [(114,71),(66,44),(38,20)]) (.empty 73)) (.split 56 (.split 44 (.split 36 (.empty 72)
    (.empty 75)) (.split 59 (.split 36 (.empty 72) (.empty 75)) (.empty 66))) (.empty 63))) (.split 52
    (.split 17 (.split 21 (.split 12 (.pack [(29,57),(48,18)]) (.split 53 (.pack [(94,67),(48,18),(100,73)])
    (.empty 25))) (.split 67 (.pack [(115,65),(116,66)]) (.empty 39))) (.split 27 (.split 6 (.split 38
    (.split 42 (.empty 83) (.split 67 (.empty 115) (.empty 74))) (.empty 10)) (.split 48
    (.pack [(90,46),(86,41)]) (.empty 20))) (.split 73 (.split 36 (.pack [(72,65),(78,71),(119,69)])
    (.split 68 (.empty 111) (.empty 75))) (.empty 45)))) (.empty 59))) (.split 52 (.split 17 (.split 21
    (.split 12 (.pack [(29,57),(48,18)]) (.split 53 (.pack [(94,67),(48,18),(100,73)]) (.empty 25)))
    (.split 67 (.pack [(115,65),(116,66)]) (.empty 39))) (.split 27 (.split 6 (.split 38 (.split 42
    (.empty 83) (.split 67 (.empty 115) (.empty 74))) (.empty 10)) (.split 48 (.pack [(90,46),(86,41)])
    (.empty 20))) (.split 73 (.split 36 (.pack [(72,65),(78,71),(119,69)]) (.split 68 (.empty 111)
    (.empty 75))) (.empty 45)))) (.empty 24))) (.empty 9))) (.split 41 (.split 32 (.split 44 (.split 69
    (.pack [(117,71),(112,66)]) (.empty 76)) (.split 59 (.split 36 (.empty 72) (.empty 75)) (.empty 66)))
    (.split 56 (.split 36 (.empty 72) (.empty 75)) (.empty 63))) (.split 66 (.split 65 (.split 36 (.split 38
    (.empty 74) (.empty 79)) (.empty 75)) (.split 71 (.split 73 (.pack [(116,79),(119,69)]) (.split 83
    (.empty 110) (.empty 120))) (.split 77 (.split 36 (.empty 72) (.empty 75)) (.empty 114)))) (.empty 73)))
    ) (.empty 22))) (.empty 57))) (.split 39 (.empty 83) (.split 64 (.pack [(111,65),(112,66)]) (.empty 71))
    )) (.empty 56))

private theorem pass_quadratic_tail_128 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_128 (insert 49 (insert 7 ∅)) (insert 29 (insert 28 (insert 13 (insert 8 (insert 1 (insert 0 ∅)))))) = true := by
  decide +kernel

private def cert_quadratic_tail_129 : Cert Face Quartet :=
  .split 29 cert_quadratic_tail_127 cert_quadratic_tail_128

private theorem pass_quadratic_tail_129 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_129 (insert 49 (insert 7 ∅)) (insert 28 (insert 13 (insert 8 (insert 1 (insert 0 ∅))))) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_127, pass_quadratic_tail_128⟩

private def cert_quadratic_tail_130 : Cert Face Quartet :=
  .split 28 cert_quadratic_tail_126 cert_quadratic_tail_129

private theorem pass_quadratic_tail_130 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_130 (insert 49 (insert 7 ∅)) (insert 13 (insert 8 (insert 1 (insert 0 ∅)))) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_126, pass_quadratic_tail_129⟩

private def cert_quadratic_tail_131 : Cert Face Quartet :=
  (.empty 21)

private theorem pass_quadratic_tail_131 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_131 (insert 7 ∅) (insert 49 (insert 13 (insert 8 (insert 1 (insert 0 ∅))))) = true := by
  decide +kernel

private def cert_quadratic_tail_132 : Cert Face Quartet :=
  .split 49 cert_quadratic_tail_130 cert_quadratic_tail_131

private theorem pass_quadratic_tail_132 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_132 (insert 7 ∅) (insert 13 (insert 8 (insert 1 (insert 0 ∅)))) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_130, pass_quadratic_tail_131⟩

private def cert_quadratic_tail_133 : Cert Face Quartet :=
  .split 13 cert_quadratic_tail_119 cert_quadratic_tail_132

private theorem pass_quadratic_tail_133 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_133 (insert 7 ∅) (insert 8 (insert 1 (insert 0 ∅))) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_119, pass_quadratic_tail_132⟩

private def cert_quadratic_tail_134 : Cert Face Quartet :=
  .split 8 cert_quadratic_tail_114 cert_quadratic_tail_133

private theorem pass_quadratic_tail_134 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_134 (insert 7 ∅) (insert 1 (insert 0 ∅)) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_114, pass_quadratic_tail_133⟩

private def cert_quadratic_tail_135 : Cert Face Quartet :=
  (.split 2 (.split 4 (.split 5 (.split 20 (.split 23 (.split 31 (.split 33 (.split 6
    (.pack [(14,21),(17,24),(49,25)]) (.split 12 (.split 24 (.empty 17) (.split 60 (.empty 49) (.empty 32)))
    (.empty 5))) (.empty 69)) (.empty 65)) (.split 44 (.split 31 (.split 33 (.split 18 (.empty 11)
    (.split 75 (.pack [(121,77),(102,56)]) (.empty 47))) (.empty 69)) (.empty 65)) (.empty 16))) (.split 41
    (.split 31 (.split 33 (.split 23 (.split 18 (.empty 11) (.split 75 (.pack [(121,77),(102,56)])
    (.empty 47))) (.split 44 (.split 29 (.split 6 (.pack [(14,21),(17,24)]) (.split 12 (.split 24
    (.empty 17) (.empty 32)) (.empty 5))) (.empty 64)) (.empty 16))) (.empty 69)) (.empty 65)) (.empty 13)))
    (.split 25 (.split 31 (.split 33 (.split 6 (.pack [(14,21),(17,24),(55,27)]) (.split 12 (.split 24
    (.empty 17) (.split 60 (.empty 103) (.empty 32))) (.empty 5))) (.empty 69)) (.empty 65)) (.split 46
    (.pack [(90,48),(84,41),(87,44)]) (.empty 18)))) (.split 19 (.pack [(15,22),(50,21)]) (.split 40
    (.empty 15) (.empty 12)))) (.split 18 (.split 31 (.split 33 (.split 4 (.split 6
    (.pack [(46,19),(17,24)]) (.split 12 (.pack [(46,19),(32,24)]) (.empty 5))) (.split 10 (.split 22
    (.empty 53) (.empty 15)) (.empty 3))) (.empty 69)) (.empty 65)) (.split 39 (.empty 83) (.empty 11))))

private theorem pass_quadratic_tail_135 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_135 (insert 9 (insert 14 (insert 3 (insert 30 (insert 28 ∅))))) (insert 7 (insert 1 (insert 0 ∅))) = true := by
  decide +kernel

private def cert_quadratic_tail_136 : Cert Face Quartet :=
  (.split 50 (.split 2 (.split 4 (.split 5 (.split 20 (.split 23 (.split 31 (.split 33 (.split 6
    (.pack [(14,21),(17,24),(49,25)]) (.split 12 (.split 16 (.split 17 (.split 38 (.split 36 (.split 51
    (.empty 58) (.split 68 (.empty 49) (.empty 95))) (.split 72 (.empty 49) (.empty 79))) (.split 53
    (.empty 25) (.empty 60))) (.split 53 (.split 27 (.split 29 (.split 34 (.split 13
    (.pack [(36,18),(49,25),(38,66)]) (.empty 6)) (.split 49 (.pack [(94,67),(49,25)]) (.empty 56)))
    (.empty 64)) (.split 73 (.pack [(120,71),(49,25),(119,69)]) (.empty 45))) (.empty 25))) (.split 37
    (.split 69 (.pack [(117,71),(49,25),(112,66)]) (.empty 41)) (.empty 9))) (.empty 5))) (.empty 69))
    (.empty 65)) (.split 44 (.split 31 (.split 33 (.split 18 (.empty 11) (.split 75
    (.pack [(121,77),(102,56)]) (.empty 47))) (.empty 69)) (.empty 65)) (.empty 16))) (.split 41 (.split 31
    (.split 33 (.split 23 (.split 18 (.empty 11) (.split 75 (.pack [(121,77),(102,56)]) (.empty 47)))
    (.split 44 (.split 29 (.split 51 (.split 6 (.pack [(14,21),(17,24)]) (.split 12 (.split 16 (.split 10
    (.split 17 (.split 34 (.split 13 (.split 18 (.empty 11) (.split 64 (.empty 111) (.empty 36))) (.empty 6)
    ) (.split 49 (.empty 92) (.empty 56))) (.split 53 (.empty 99) (.empty 25))) (.split 15 (.split 22
    (.empty 46) (.empty 40)) (.empty 23))) (.split 37 (.split 10 (.split 17 (.split 27
    (.pack [(51,79),(54,82)]) (.split 73 (.pack [(120,71),(119,69)]) (.empty 45))) (.split 53 (.empty 99)
    (.empty 25))) (.split 15 (.pack [(40,22),(43,25)]) (.empty 23))) (.empty 9))) (.empty 5))) (.empty 95))
    (.empty 64)) (.empty 16))) (.empty 69)) (.empty 65)) (.empty 13))) (.split 25 (.split 31 (.split 33
    (.split 6 (.pack [(14,21),(17,24),(55,27)]) (.split 12 (.split 17 (.split 38 (.split 36 (.split 51
    (.empty 58) (.split 68 (.empty 111) (.empty 95))) (.split 72 (.empty 55) (.empty 79))) (.split 53
    (.empty 25) (.empty 60))) (.split 53 (.split 51 (.pack [(99,72),(55,27)]) (.split 68 (.empty 111)
    (.empty 95))) (.empty 25))) (.empty 5))) (.empty 69)) (.empty 65)) (.split 46
    (.pack [(90,48),(84,41),(87,44)]) (.empty 18)))) (.split 19 (.pack [(15,22),(50,21)]) (.split 40
    (.empty 15) (.empty 12)))) (.split 18 (.split 31 (.split 33 (.split 4 (.split 6
    (.pack [(46,19),(17,24)]) (.split 12 (.split 17 (.split 38 (.split 36 (.split 51 (.empty 58) (.split 68
    (.empty 46) (.empty 95))) (.split 72 (.empty 46) (.empty 79))) (.split 53 (.empty 25) (.empty 60)))
    (.split 53 (.split 51 (.pack [(99,72),(46,19)]) (.split 68 (.empty 46) (.empty 95))) (.empty 25)))
    (.empty 5))) (.split 10 (.split 22 (.empty 30) (.empty 15)) (.empty 3))) (.empty 69)) (.empty 65))
    (.split 39 (.empty 83) (.empty 11)))) (.empty 22))

private theorem pass_quadratic_tail_136 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_136 (insert 14 (insert 3 (insert 30 (insert 28 ∅)))) (insert 9 (insert 7 (insert 1 (insert 0 ∅)))) = true := by
  decide +kernel

private def cert_quadratic_tail_137 : Cert Face Quartet :=
  .split 9 cert_quadratic_tail_135 cert_quadratic_tail_136

private theorem pass_quadratic_tail_137 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_137 (insert 14 (insert 3 (insert 30 (insert 28 ∅)))) (insert 7 (insert 1 (insert 0 ∅))) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_135, pass_quadratic_tail_136⟩

private def cert_quadratic_tail_138 : Cert Face Quartet :=
  (.split 35 (.split 2 (.split 4 (.split 5 (.split 20 (.split 23 (.split 31 (.split 33 (.split 6
    (.pack [(14,21),(17,24),(49,25)]) (.split 12 (.split 16 (.split 17 (.split 24 (.empty 17) (.split 70
    (.split 25 (.empty 55) (.empty 49)) (.empty 42))) (.split 53 (.split 27 (.split 29 (.split 34 (.split 13
    (.split 66 (.pack [(114,71),(52,25)]) (.empty 38)) (.empty 6)) (.split 49 (.pack [(94,67),(49,25)])
    (.empty 56))) (.empty 64)) (.split 73 (.pack [(120,71),(49,25),(119,69)]) (.empty 45))) (.empty 25)))
    (.split 37 (.split 17 (.split 24 (.empty 17) (.split 70 (.pack [(49,25),(45,27)]) (.empty 42)))
    (.split 53 (.split 13 (.split 34 (.split 36 (.pack [(72,65),(78,71)]) (.split 68 (.empty 49) (.empty 75)
    )) (.empty 6)) (.split 66 (.split 29 (.split 34 (.empty 6) (.split 49 (.pack [(94,67),(114,71)])
    (.empty 56))) (.empty 64)) (.empty 38))) (.empty 25))) (.empty 9))) (.empty 5))) (.empty 69))
    (.empty 65)) (.split 44 (.split 31 (.split 33 (.split 18 (.empty 11) (.split 75
    (.pack [(121,77),(102,56)]) (.empty 47))) (.empty 69)) (.empty 65)) (.empty 16))) (.split 41 (.split 31
    (.split 33 (.split 23 (.split 18 (.empty 11) (.split 75 (.pack [(121,77),(102,56)]) (.empty 47)))
    (.split 44 (.split 29 (.split 36 (.split 38 (.split 6 (.pack [(14,21),(17,24)]) (.split 12 (.split 17
    (.split 24 (.empty 17) (.split 70 (.empty 77) (.empty 42))) (.empty 10)) (.empty 5))) (.empty 79))
    (.empty 75)) (.empty 64)) (.empty 16))) (.empty 69)) (.empty 65)) (.empty 13))) (.split 25 (.split 31
    (.split 33 (.split 6 (.pack [(14,21),(17,24),(55,27)]) (.split 12 (.split 17 (.split 24 (.empty 17)
    (.split 70 (.pack [(55,27),(49,20),(52,23)]) (.empty 42))) (.split 53 (.split 36 (.split 38 (.empty 10)
    (.split 72 (.empty 55) (.empty 79))) (.split 68 (.empty 111) (.empty 75))) (.empty 25))) (.empty 5)))
    (.empty 69)) (.empty 65)) (.split 46 (.pack [(90,48),(84,41),(87,44)]) (.empty 18)))) (.split 19
    (.pack [(15,22),(50,21)]) (.split 40 (.empty 15) (.empty 12)))) (.split 18 (.split 31 (.split 33
    (.split 4 (.split 6 (.pack [(46,19),(17,24)]) (.split 12 (.split 17 (.pack [(46,19),(42,24)]) (.split 53
    (.split 13 (.split 36 (.split 38 (.empty 10) (.split 72 (.empty 46) (.empty 79))) (.split 68 (.empty 46)
    (.empty 75))) (.split 64 (.empty 46) (.empty 36))) (.empty 25))) (.empty 5))) (.split 10 (.split 22
    (.empty 53) (.empty 15)) (.empty 3))) (.empty 69)) (.empty 65)) (.split 39 (.empty 83) (.empty 11))))
    (.empty 7))

private theorem pass_quadratic_tail_138 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_138 (insert 3 (insert 30 (insert 28 ∅))) (insert 14 (insert 7 (insert 1 (insert 0 ∅)))) = true := by
  decide +kernel

private def cert_quadratic_tail_139 : Cert Face Quartet :=
  .split 14 cert_quadratic_tail_137 cert_quadratic_tail_138

private theorem pass_quadratic_tail_139 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_139 (insert 3 (insert 30 (insert 28 ∅))) (insert 7 (insert 1 (insert 0 ∅))) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_137, pass_quadratic_tail_138⟩

private def cert_quadratic_tail_140 : Cert Face Quartet :=
  (.split 9 (.split 14 (.split 35 (.split 8 (.split 10 (.split 12 (.split 21 (.split 31 (.split 33
    (.split 24 (.split 17 (.split 29 (.split 36 (.split 38 (.split 4 (.split 5 (.split 16 (.split 11
    (.pack [(35,27),(28,20),(31,23)]) (.split 25 (.empty 55) (.empty 33))) (.split 37
    (.pack [(78,71),(80,73)]) (.empty 9))) (.split 25 (.empty 55) (.empty 18))) (.split 15 (.empty 40)
    (.empty 8))) (.empty 79)) (.empty 75)) (.empty 61)) (.empty 42)) (.split 60 (.empty 48) (.empty 32)))
    (.empty 69)) (.empty 65)) (.split 57 (.empty 103) (.empty 29))) (.split 26 (.split 29 (.split 31
    (.split 33 (.split 6 (.split 36 (.split 38 (.split 4 (.empty 19) (.split 15 (.pack [(40,22),(55,27)])
    (.empty 8))) (.empty 79)) (.empty 75)) (.empty 5)) (.empty 64)) (.empty 62)) (.empty 61)) (.empty 34)))
    (.split 19 (.pack [(30,22),(50,21)]) (.split 55 (.empty 30) (.empty 27)))) (.split 18 (.split 31
    (.split 33 (.split 4 (.split 6 (.split 17 (.split 10 (.split 12 (.pack [(46,19),(32,24)]) (.split 26
    (.empty 19) (.empty 34))) (.split 22 (.empty 15) (.empty 30))) (.split 38 (.split 10 (.split 12
    (.pack [(46,19),(32,24)]) (.split 26 (.empty 19) (.empty 34))) (.split 22 (.empty 15) (.empty 30)))
    (.empty 10))) (.split 12 (.pack [(46,19),(32,24)]) (.empty 5))) (.split 10 (.split 6
    (.pack [(19,26),(46,19)]) (.split 12 (.pack [(46,19),(32,24)]) (.empty 5))) (.empty 3))) (.empty 69))
    (.empty 65)) (.split 54 (.empty 103) (.empty 26)))) (.empty 7)) (.split 50 (.split 8 (.split 10
    (.split 12 (.split 21 (.split 31 (.split 33 (.split 24 (.split 29 (.split 51 (.split 17 (.split 11
    (.pack [(35,27),(28,20),(31,23)]) (.split 25 (.empty 55) (.empty 33))) (.split 53 (.empty 99)
    (.empty 25))) (.empty 95)) (.empty 61)) (.split 60 (.empty 48) (.empty 32))) (.empty 69)) (.empty 65))
    (.split 57 (.empty 103) (.empty 29))) (.split 26 (.split 29 (.split 31 (.split 33 (.split 6 (.split 51
    (.split 17 (.split 24 (.empty 17) (.split 70 (.empty 55) (.empty 42))) (.split 38 (.split 15 (.empty 23)
    (.empty 44)) (.empty 10))) (.empty 95)) (.empty 5)) (.empty 64)) (.empty 62)) (.empty 61)) (.empty 34)))
    (.split 19 (.pack [(30,22),(50,21)]) (.split 55 (.empty 30) (.empty 27)))) (.split 18 (.split 31
    (.split 33 (.split 4 (.split 6 (.split 17 (.pack [(46,19),(42,24)]) (.split 38 (.split 10 (.split 12
    (.pack [(46,19),(32,24)]) (.split 26 (.empty 19) (.empty 34))) (.split 22 (.empty 15) (.empty 30)))
    (.empty 10))) (.split 12 (.pack [(46,19),(32,24)]) (.empty 5))) (.split 10 (.split 6
    (.pack [(19,26),(46,19)]) (.split 12 (.pack [(46,19),(32,24)]) (.empty 5))) (.empty 3))) (.empty 69))
    (.empty 65)) (.split 54 (.empty 103) (.empty 26)))) (.empty 22))) (.empty 2))

private theorem pass_quadratic_tail_140 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_140 (insert 30 (insert 28 ∅)) (insert 3 (insert 7 (insert 1 (insert 0 ∅)))) = true := by
  decide +kernel

private def cert_quadratic_tail_141 : Cert Face Quartet :=
  .split 3 cert_quadratic_tail_139 cert_quadratic_tail_140

private theorem pass_quadratic_tail_141 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_141 (insert 30 (insert 28 ∅)) (insert 7 (insert 1 (insert 0 ∅))) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_139, pass_quadratic_tail_140⟩

private def cert_quadratic_tail_142 : Cert Face Quartet :=
  (.split 33 (.split 45 (.empty 83) (.split 60 (.empty 103) (.empty 67))) (.empty 69))

private theorem pass_quadratic_tail_142 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_142 (insert 31 (insert 35 (insert 28 ∅))) (insert 30 (insert 7 (insert 1 (insert 0 ∅)))) = true := by
  decide +kernel

private def cert_quadratic_tail_143 : Cert Face Quartet :=
  (.split 38 (.split 6 (.split 5 (.split 27 (.split 16 (.split 20 (.split 2 (.split 21
    (.pack [(48,18),(49,25)]) (.split 42 (.empty 47) (.empty 14))) (.split 41
    (.pack [(82,75),(49,25),(54,23)]) (.empty 13))) (.split 21 (.split 2 (.split 41
    (.pack [(48,18),(82,75)]) (.empty 13)) (.empty 14)) (.split 79 (.pack [(124,77),(86,41)]) (.empty 51))))
    (.split 37 (.split 46 (.pack [(90,48),(84,41)]) (.split 71 (.pack [(80,73),(114,66),(51,20),(54,23)])
    (.empty 78))) (.empty 9))) (.split 48 (.pack [(90,46),(86,41),(89,44)]) (.empty 20))) (.split 25
    (.split 26 (.empty 19) (.split 27 (.split 19 (.empty 46) (.split 20 (.split 18 (.empty 46) (.split 23
    (.split 11 (.split 10 (.empty 3) (.empty 33)) (.split 12 (.split 33 (.empty 67) (.empty 5)) (.split 63
    (.empty 106) (.empty 35)))) (.split 75 (.empty 52) (.empty 47)))) (.split 77 (.empty 51) (.empty 49))))
    (.split 83 (.pack [(110,63),(120,73)]) (.empty 55)))) (.split 46 (.pack [(90,48),(84,41),(87,44)])
    (.empty 18)))) (.split 17 (.split 5 (.split 16 (.split 13 (.split 15 (.empty 8) (.split 19
    (.pack [(50,21),(46,18)]) (.split 65 (.split 49 (.split 8 (.split 10 (.empty 3) (.empty 27)) (.empty 21)
    ) (.split 51 (.split 10 (.empty 3) (.empty 23)) (.empty 92))) (.empty 37)))) (.split 21 (.split 18
    (.empty 46) (.split 24 (.split 14 (.split 9 (.split 8 (.split 10 (.empty 3) (.empty 27)) (.empty 26))
    (.split 50 (.split 51 (.split 10 (.empty 3) (.split 15 (.empty 8) (.empty 23))) (.empty 95)) (.empty 22)
    )) (.split 23 (.pack [(52,25),(54,27)]) (.split 69 (.empty 117) (.empty 41)))) (.split 76 (.empty 83)
    (.empty 48)))) (.split 67 (.pack [(115,65),(116,66)]) (.empty 39)))) (.split 37 (.split 46
    (.pack [(90,48),(84,41),(87,44)]) (.split 71 (.split 48 (.empty 90) (.split 73 (.split 65 (.empty 119)
    (.split 66 (.pack [(116,79),(119,69)]) (.split 77 (.empty 121) (.empty 114)))) (.empty 80))) (.empty 78)
    )) (.empty 9))) (.split 25 (.split 26 (.pack [(49,20),(52,23)]) (.split 27 (.split 48 (.empty 90)
    (.empty 20)) (.split 83 (.pack [(110,63),(120,73)]) (.empty 55)))) (.split 46
    (.pack [(90,48),(84,41),(87,44)]) (.empty 18)))) (.empty 10))) (.split 72 (.empty 118) (.empty 79)))

private theorem pass_quadratic_tail_143 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_143 (insert 4 (insert 36 (insert 35 (insert 28 ∅)))) (insert 31 (insert 30 (insert 7 (insert 1 (insert 0 ∅))))) = true := by
  decide +kernel

private def cert_quadratic_tail_144 : Cert Face Quartet :=
  (.split 15 (.split 10 (.split 12 (.split 17 (.split 38 (.split 11 (.split 27 (.split 16 (.split 20
    (.split 8 (.split 21 (.pack [(48,18),(49,25)]) (.split 57 (.empty 47) (.empty 29))) (.split 56
    (.pack [(102,75),(49,25),(54,23)]) (.empty 28))) (.split 21 (.split 8 (.split 56
    (.pack [(48,18),(102,75)]) (.empty 28)) (.empty 29)) (.split 79 (.pack [(124,77),(86,41)]) (.empty 51)))
    ) (.split 52 (.split 25 (.split 19 (.empty 46) (.split 20 (.split 13 (.split 8 (.split 21 (.empty 48)
    (.empty 29)) (.split 56 (.pack [(102,75),(52,23)]) (.empty 28))) (.empty 37)) (.split 77 (.empty 51)
    (.empty 49)))) (.split 71 (.pack [(120,73),(114,66),(51,20),(54,23)]) (.empty 43))) (.empty 24)))
    (.split 63 (.split 16 (.split 56 (.split 59 (.split 13 (.split 14 (.empty 36) (.empty 42)) (.empty 37))
    (.split 82 (.empty 89) (.empty 109))) (.split 57 (.empty 103) (.split 79 (.pack [(124,77),(86,41)])
    (.empty 106)))) (.split 52 (.pack [(106,56),(109,59),(43,25)]) (.empty 24))) (.empty 35))) (.split 25
    (.split 26 (.empty 44) (.split 27 (.split 19 (.empty 46) (.split 20 (.split 13 (.split 18 (.empty 46)
    (.split 23 (.split 14 (.empty 40) (.split 24 (.empty 48) (.empty 42))) (.split 75 (.empty 52)
    (.empty 47)))) (.empty 37)) (.split 77 (.empty 51) (.empty 49)))) (.split 83 (.pack [(110,63),(120,73)])
    (.empty 55)))) (.split 61 (.split 56 (.split 59 (.split 8 (.empty 29) (.empty 28)) (.empty 107))
    (.split 77 (.empty 107) (.empty 104))) (.empty 33)))) (.split 72 (.empty 118) (.empty 79))) (.split 53
    (.split 26 (.split 6 (.split 33 (.empty 67) (.empty 5)) (.empty 19)) (.split 72 (.empty 118) (.empty 44)
    )) (.empty 25))) (.split 26 (.split 6 (.split 38 (.split 13 (.split 25 (.pack [(49,20),(52,23)])
    (.split 27 (.split 11 (.split 16 (.split 20 (.empty 49) (.split 21 (.empty 48) (.split 79 (.empty 54)
    (.empty 51)))) (.split 52 (.pack [(43,71),(38,20)]) (.empty 24))) (.empty 33)) (.split 83 (.empty 110)
    (.empty 55)))) (.split 19 (.empty 46) (.empty 37))) (.empty 79)) (.empty 19)) (.empty 34))) (.split 51
    (.split 38 (.split 6 (.split 26 (.split 13 (.split 25 (.pack [(49,20),(52,23)]) (.split 27 (.split 16
    (.split 20 (.empty 49) (.split 21 (.empty 48) (.split 79 (.empty 54) (.empty 51)))) (.split 71
    (.empty 38) (.empty 43))) (.split 83 (.empty 110) (.empty 55)))) (.split 19 (.empty 46) (.empty 37)))
    (.empty 19)) (.split 17 (.split 13 (.split 16 (.split 14 (.split 22 (.pack [(53,24),(36,18)]) (.split 68
    (.pack [(111,64),(117,69)]) (.empty 40))) (.split 23 (.split 24 (.pack [(48,18),(52,25),(54,27)])
    (.split 70 (.empty 77) (.empty 42))) (.split 69 (.split 24 (.pack [(117,71),(48,18),(112,66)])
    (.split 70 (.empty 77) (.empty 42))) (.empty 41)))) (.split 20 (.split 25 (.split 27 (.split 5
    (.pack [(18,46),(47,23)]) (.split 48 (.empty 86) (.empty 20))) (.split 73 (.pack [(55,83),(119,69)])
    (.empty 45))) (.split 71 (.pack [(49,77),(120,73),(47,23)]) (.empty 43))) (.split 66 (.split 25
    (.pack [(49,77),(45,27),(52,23)]) (.split 71 (.split 73 (.pack [(116,79),(119,69)]) (.split 83
    (.empty 45) (.empty 120))) (.empty 43))) (.empty 38)))) (.split 19 (.pack [(39,21),(46,18)]) (.split 65
    (.split 21 (.empty 48) (.split 67 (.empty 114) (.empty 39))) (.empty 37)))) (.empty 10))) (.split 72
    (.empty 118) (.empty 79))) (.empty 23))) (.empty 8))

private theorem pass_quadratic_tail_144 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_144 (insert 36 (insert 35 (insert 28 ∅))) (insert 4 (insert 31 (insert 30 (insert 7 (insert 1 (insert 0 ∅)))))) = true := by
  decide +kernel

private def cert_quadratic_tail_145 : Cert Face Quartet :=
  .split 4 cert_quadratic_tail_143 cert_quadratic_tail_144

private theorem pass_quadratic_tail_145 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_145 (insert 36 (insert 35 (insert 28 ∅))) (insert 31 (insert 30 (insert 7 (insert 1 (insert 0 ∅))))) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_143, pass_quadratic_tail_144⟩

private def cert_quadratic_tail_146 : Cert Face Quartet :=
  (.split 51 (.split 43 (.empty 81) (.split 68 (.pack [(111,64),(117,69)]) (.empty 75))) (.empty 58))

private theorem pass_quadratic_tail_146 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_146 (insert 35 (insert 28 ∅)) (insert 36 (insert 31 (insert 30 (insert 7 (insert 1 (insert 0 ∅)))))) = true := by
  decide +kernel

private def cert_quadratic_tail_147 : Cert Face Quartet :=
  .split 36 cert_quadratic_tail_145 cert_quadratic_tail_146

private theorem pass_quadratic_tail_147 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_147 (insert 35 (insert 28 ∅)) (insert 31 (insert 30 (insert 7 (insert 1 (insert 0 ∅))))) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_145, pass_quadratic_tail_146⟩

private def cert_quadratic_tail_148 : Cert Face Quartet :=
  .split 31 cert_quadratic_tail_142 cert_quadratic_tail_147

private theorem pass_quadratic_tail_148 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_148 (insert 35 (insert 28 ∅)) (insert 30 (insert 7 (insert 1 (insert 0 ∅)))) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_142, pass_quadratic_tail_147⟩

private def cert_quadratic_tail_149 : Cert Face Quartet :=
  (.split 33 (.split 45 (.empty 83) (.split 60 (.empty 103) (.empty 67))) (.empty 69))

private theorem pass_quadratic_tail_149 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_149 (insert 31 (insert 50 (insert 28 ∅))) (insert 35 (insert 30 (insert 7 (insert 1 (insert 0 ∅))))) = true := by
  decide +kernel

private def cert_quadratic_tail_150 : Cert Face Quartet :=
  (.split 4 (.split 38 (.split 45 (.empty 83) (.split 70 (.split 6 (.split 51 (.split 10 (.empty 3)
    (.split 15 (.empty 8) (.empty 23))) (.split 68 (.empty 75) (.empty 95))) (.split 17 (.split 51
    (.split 10 (.empty 3) (.split 15 (.empty 8) (.empty 23))) (.split 68 (.empty 75) (.empty 95)))
    (.empty 10))) (.empty 77))) (.split 72 (.empty 118) (.empty 79))) (.split 15 (.split 10 (.split 12
    (.split 17 (.split 38 (.split 45 (.empty 83) (.split 70 (.split 51 (.empty 23) (.split 68 (.empty 75)
    (.empty 95))) (.empty 77))) (.split 72 (.empty 118) (.empty 79))) (.split 53 (.split 26 (.split 6
    (.split 33 (.empty 67) (.empty 5)) (.empty 19)) (.split 72 (.empty 118) (.empty 44))) (.empty 25)))
    (.split 26 (.split 6 (.split 38 (.pack [(77,70),(55,27)]) (.empty 79)) (.empty 19)) (.empty 34)))
    (.split 51 (.split 38 (.split 45 (.empty 83) (.split 70 (.split 6 (.split 26 (.empty 55) (.empty 19))
    (.split 17 (.split 13 (.split 16 (.split 14 (.pack [(40,22),(36,18)]) (.split 23 (.split 22 (.empty 46)
    (.split 25 (.pack [(43,71),(55,27)]) (.split 80 (.empty 47) (.empty 52)))) (.split 69
    (.pack [(117,71),(119,73)]) (.empty 41)))) (.split 20 (.pack [(43,25),(45,27),(47,23)]) (.split 66
    (.split 71 (.empty 120) (.split 77 (.empty 43) (.empty 114))) (.empty 38)))) (.split 19 (.empty 39)
    (.split 65 (.empty 39) (.empty 37)))) (.empty 10))) (.empty 77))) (.split 72 (.empty 118) (.empty 79)))
    (.empty 23))) (.empty 8)))

private theorem pass_quadratic_tail_150 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_150 (insert 36 (insert 50 (insert 28 ∅))) (insert 31 (insert 35 (insert 30 (insert 7 (insert 1 (insert 0 ∅)))))) = true := by
  decide +kernel

private def cert_quadratic_tail_151 : Cert Face Quartet :=
  (.split 51 (.split 10 (.split 12 (.split 17 (.split 11 (.split 27 (.split 16 (.split 20 (.split 8
    (.split 21 (.pack [(48,18),(49,25)]) (.split 57 (.empty 47) (.empty 29))) (.split 56
    (.pack [(102,75),(49,25),(54,23)]) (.empty 28))) (.split 21 (.split 8 (.split 56
    (.pack [(48,18),(102,75)]) (.empty 28)) (.empty 29)) (.split 79 (.pack [(124,77),(86,41)]) (.empty 51)))
    ) (.split 52 (.split 61 (.pack [(104,56),(107,59)]) (.split 71
    (.pack [(120,73),(114,66),(51,20),(54,23)]) (.empty 98))) (.empty 24))) (.split 63 (.split 16 (.split 56
    (.split 59 (.split 13 (.split 15 (.empty 23) (.empty 37)) (.empty 39)) (.split 82 (.empty 89)
    (.empty 109))) (.split 57 (.empty 103) (.split 79 (.pack [(124,77),(86,41)]) (.empty 106)))) (.split 52
    (.pack [(98,71),(106,56),(109,59)]) (.empty 24))) (.empty 35))) (.split 25 (.split 26
    (.pack [(49,20),(52,23)]) (.split 27 (.split 19 (.empty 46) (.split 20 (.split 18 (.empty 46) (.split 23
    (.split 13 (.split 15 (.empty 23) (.empty 37)) (.split 21 (.empty 48) (.empty 39))) (.split 75
    (.empty 52) (.empty 47)))) (.split 77 (.empty 51) (.empty 49)))) (.split 83 (.pack [(110,63),(120,73)])
    (.empty 55)))) (.split 61 (.split 56 (.split 59 (.split 8 (.empty 29) (.empty 28)) (.empty 107))
    (.split 77 (.empty 107) (.empty 104))) (.empty 33)))) (.split 53 (.split 72 (.empty 118) (.empty 99))
    (.empty 25))) (.split 26 (.split 4 (.empty 3) (.split 6 (.split 17 (.split 25 (.pack [(49,20),(52,23)])
    (.split 27 (.split 11 (.split 16 (.split 13 (.split 15 (.empty 8) (.empty 37)) (.split 21 (.empty 48)
    (.empty 39))) (.split 52 (.pack [(98,71),(51,20)]) (.empty 24))) (.empty 33)) (.split 83 (.empty 110)
    (.empty 55)))) (.split 38 (.empty 79) (.empty 10))) (.empty 19))) (.empty 34))) (.split 15 (.split 4
    (.split 5 (.split 16 (.split 13 (.split 14 (.split 3 (.split 22 (.pack [(53,24),(36,18)]) (.split 68
    (.pack [(111,64),(117,69)]) (.empty 40))) (.empty 7)) (.split 23 (.split 3 (.empty 7) (.split 44
    (.split 17 (.pack [(42,24),(82,75),(52,25)]) (.split 26 (.empty 45) (.empty 44))) (.empty 16)))
    (.split 69 (.split 37 (.empty 9) (.split 44 (.split 17 (.pack [(42,24),(117,71),(82,75)]) (.split 26
    (.empty 45) (.empty 44))) (.empty 76))) (.empty 41)))) (.split 19 (.pack [(50,21),(46,18)]) (.split 65
    (.split 17 (.split 34 (.pack [(71,64),(39,21)]) (.empty 72)) (.empty 44)) (.empty 37)))) (.split 37
    (.split 25 (.split 44 (.pack [(82,75),(55,27),(49,20),(52,23)]) (.split 69
    (.pack [(117,71),(112,66),(55,27),(49,20)]) (.empty 76))) (.split 71 (.split 44
    (.pack [(82,75),(120,73),(114,66)]) (.split 69 (.split 73 (.split 13 (.split 17 (.split 66 (.empty 116)
    (.split 77 (.empty 38) (.empty 114))) (.empty 44)) (.empty 37)) (.split 83 (.empty 110) (.empty 120)))
    (.empty 76))) (.empty 43))) (.empty 9))) (.split 25 (.split 26 (.pack [(49,20),(52,23)]) (.split 27
    (.split 17 (.split 6 (.split 19 (.empty 46) (.split 20 (.split 13 (.split 18 (.empty 46) (.split 23
    (.split 14 (.empty 40) (.split 24 (.empty 48) (.empty 42))) (.split 75 (.empty 52) (.empty 47))))
    (.empty 37)) (.split 77 (.empty 51) (.empty 49)))) (.split 48 (.empty 90) (.empty 20))) (.empty 44))
    (.split 83 (.pack [(110,63),(120,73)]) (.empty 55)))) (.split 46 (.pack [(90,48),(84,41),(87,44)])
    (.empty 18)))) (.empty 8)) (.empty 23))) (.empty 58))

private theorem pass_quadratic_tail_151 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_151 (insert 50 (insert 28 ∅)) (insert 36 (insert 31 (insert 35 (insert 30 (insert 7 (insert 1 (insert 0 ∅))))))) = true := by
  decide +kernel

private def cert_quadratic_tail_152 : Cert Face Quartet :=
  .split 36 cert_quadratic_tail_150 cert_quadratic_tail_151

private theorem pass_quadratic_tail_152 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_152 (insert 50 (insert 28 ∅)) (insert 31 (insert 35 (insert 30 (insert 7 (insert 1 (insert 0 ∅)))))) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_150, pass_quadratic_tail_151⟩

private def cert_quadratic_tail_153 : Cert Face Quartet :=
  .split 31 cert_quadratic_tail_149 cert_quadratic_tail_152

private theorem pass_quadratic_tail_153 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_153 (insert 50 (insert 28 ∅)) (insert 35 (insert 30 (insert 7 (insert 1 (insert 0 ∅))))) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_149, pass_quadratic_tail_152⟩

private def cert_quadratic_tail_154 : Cert Face Quartet :=
  (.empty 57)

private theorem pass_quadratic_tail_154 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_154 (insert 28 ∅) (insert 50 (insert 35 (insert 30 (insert 7 (insert 1 (insert 0 ∅)))))) = true := by
  decide +kernel

private def cert_quadratic_tail_155 : Cert Face Quartet :=
  .split 50 cert_quadratic_tail_153 cert_quadratic_tail_154

private theorem pass_quadratic_tail_155 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_155 (insert 28 ∅) (insert 35 (insert 30 (insert 7 (insert 1 (insert 0 ∅))))) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_153, pass_quadratic_tail_154⟩

private def cert_quadratic_tail_156 : Cert Face Quartet :=
  .split 35 cert_quadratic_tail_148 cert_quadratic_tail_155

private theorem pass_quadratic_tail_156 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_156 (insert 28 ∅) (insert 30 (insert 7 (insert 1 (insert 0 ∅)))) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_148, pass_quadratic_tail_155⟩

private def cert_quadratic_tail_157 : Cert Face Quartet :=
  .split 30 cert_quadratic_tail_141 cert_quadratic_tail_156

private theorem pass_quadratic_tail_157 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_157 (insert 28 ∅) (insert 7 (insert 1 (insert 0 ∅))) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_141, pass_quadratic_tail_156⟩

private def cert_quadratic_tail_158 : Cert Face Quartet :=
  (.empty 0)

private theorem pass_quadratic_tail_158 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_158 ∅ (insert 28 (insert 7 (insert 1 (insert 0 ∅)))) = true := by
  decide +kernel

private def cert_quadratic_tail_159 : Cert Face Quartet :=
  .split 28 cert_quadratic_tail_157 cert_quadratic_tail_158

private theorem pass_quadratic_tail_159 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_159 ∅ (insert 7 (insert 1 (insert 0 ∅))) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_157, pass_quadratic_tail_158⟩

private def cert_quadratic_tail_160 : Cert Face Quartet :=
  .split 7 cert_quadratic_tail_134 cert_quadratic_tail_159

private theorem pass_quadratic_tail_160 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_160 ∅ (insert 1 (insert 0 ∅)) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_134, pass_quadratic_tail_159⟩

private def cert_quadratic_tail_161 : Cert Face Quartet :=
  .split 1 cert_quadratic_tail_113 cert_quadratic_tail_160

private theorem pass_quadratic_tail_161 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_161 ∅ (insert 0 ∅) = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_113, pass_quadratic_tail_160⟩

private def cert_quadratic_tail_162 : Cert Face Quartet :=
  .split 0 cert_quadratic_tail_88 cert_quadratic_tail_161

private theorem pass_quadratic_tail_162 :
    check (price 4 1 0 0) 122974560 original faces cert_quadratic_tail_162 ∅ ∅ = true :=
  Bool.and_eq_true_iff.mpr ⟨pass_quadratic_tail_88, pass_quadratic_tail_161⟩

theorem quadratic_tail (X : Finset Face) (clean : Feasible X) :
    122974560 ≤ weight (price 4 1 0 0) X :=
  lower_of_check _ _ cert_quadratic_tail_162 pass_quadratic_tail_162 X clean

end W390NineCertificate
