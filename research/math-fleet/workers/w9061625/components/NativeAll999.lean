import PrimeCertificateScalarSound
import CertRangeO000
import CertRangeO016
import CertRangeO032
import CertRangeO048
import CertRangeO064
import CertRangeO080
import CertRangeO096
import CertRangeO112
import CertRangeO128
import CertRangeO144
import CertRangeO160
import CertRangeW000
import CertRangeW016
import CertRangeW032
import CertRangeW048
import CertRangeW064
import CertRangeW080
import CertRangeW096
import CertRangeW112

namespace PartitionPrimeNative
open PartitionPrimeCertificate PartitionPrimeData A239207Counts

private def oBlock (b : Nat) := checkBlock ordinaryOK ordinaryCount 64 b
private theorem oRouting : ∀ b, b ≤ 170 → oBlock b = true
  | 0, _ => CertRangeO000.export0
  | 1, _ => CertRangeO000.export1
  | 2, _ => CertRangeO000.export2
  | 3, _ => CertRangeO000.export3
  | 4, _ => CertRangeO000.export4
  | 5, _ => CertRangeO000.export5
  | 6, _ => CertRangeO000.export6
  | 7, _ => CertRangeO000.export7
  | 8, _ => CertRangeO000.export8
  | 9, _ => CertRangeO000.export9
  | 10, _ => CertRangeO000.export10
  | 11, _ => CertRangeO000.export11
  | 12, _ => CertRangeO000.export12
  | 13, _ => CertRangeO000.export13
  | 14, _ => CertRangeO000.export14
  | 15, _ => CertRangeO000.export15
  | 16, _ => CertRangeO016.export16
  | 17, _ => CertRangeO016.export17
  | 18, _ => CertRangeO016.export18
  | 19, _ => CertRangeO016.export19
  | 20, _ => CertRangeO016.export20
  | 21, _ => CertRangeO016.export21
  | 22, _ => CertRangeO016.export22
  | 23, _ => CertRangeO016.export23
  | 24, _ => CertRangeO016.export24
  | 25, _ => CertRangeO016.export25
  | 26, _ => CertRangeO016.export26
  | 27, _ => CertRangeO016.export27
  | 28, _ => CertRangeO016.export28
  | 29, _ => CertRangeO016.export29
  | 30, _ => CertRangeO016.export30
  | 31, _ => CertRangeO016.export31
  | 32, _ => CertRangeO032.export32
  | 33, _ => CertRangeO032.export33
  | 34, _ => CertRangeO032.export34
  | 35, _ => CertRangeO032.export35
  | 36, _ => CertRangeO032.export36
  | 37, _ => CertRangeO032.export37
  | 38, _ => CertRangeO032.export38
  | 39, _ => CertRangeO032.export39
  | 40, _ => CertRangeO032.export40
  | 41, _ => CertRangeO032.export41
  | 42, _ => CertRangeO032.export42
  | 43, _ => CertRangeO032.export43
  | 44, _ => CertRangeO032.export44
  | 45, _ => CertRangeO032.export45
  | 46, _ => CertRangeO032.export46
  | 47, _ => CertRangeO032.export47
  | 48, _ => CertRangeO048.export48
  | 49, _ => CertRangeO048.export49
  | 50, _ => CertRangeO048.export50
  | 51, _ => CertRangeO048.export51
  | 52, _ => CertRangeO048.export52
  | 53, _ => CertRangeO048.export53
  | 54, _ => CertRangeO048.export54
  | 55, _ => CertRangeO048.export55
  | 56, _ => CertRangeO048.export56
  | 57, _ => CertRangeO048.export57
  | 58, _ => CertRangeO048.export58
  | 59, _ => CertRangeO048.export59
  | 60, _ => CertRangeO048.export60
  | 61, _ => CertRangeO048.export61
  | 62, _ => CertRangeO048.export62
  | 63, _ => CertRangeO048.export63
  | 64, _ => CertRangeO064.export64
  | 65, _ => CertRangeO064.export65
  | 66, _ => CertRangeO064.export66
  | 67, _ => CertRangeO064.export67
  | 68, _ => CertRangeO064.export68
  | 69, _ => CertRangeO064.export69
  | 70, _ => CertRangeO064.export70
  | 71, _ => CertRangeO064.export71
  | 72, _ => CertRangeO064.export72
  | 73, _ => CertRangeO064.export73
  | 74, _ => CertRangeO064.export74
  | 75, _ => CertRangeO064.export75
  | 76, _ => CertRangeO064.export76
  | 77, _ => CertRangeO064.export77
  | 78, _ => CertRangeO064.export78
  | 79, _ => CertRangeO064.export79
  | 80, _ => CertRangeO080.export80
  | 81, _ => CertRangeO080.export81
  | 82, _ => CertRangeO080.export82
  | 83, _ => CertRangeO080.export83
  | 84, _ => CertRangeO080.export84
  | 85, _ => CertRangeO080.export85
  | 86, _ => CertRangeO080.export86
  | 87, _ => CertRangeO080.export87
  | 88, _ => CertRangeO080.export88
  | 89, _ => CertRangeO080.export89
  | 90, _ => CertRangeO080.export90
  | 91, _ => CertRangeO080.export91
  | 92, _ => CertRangeO080.export92
  | 93, _ => CertRangeO080.export93
  | 94, _ => CertRangeO080.export94
  | 95, _ => CertRangeO080.export95
  | 96, _ => CertRangeO096.export96
  | 97, _ => CertRangeO096.export97
  | 98, _ => CertRangeO096.export98
  | 99, _ => CertRangeO096.export99
  | 100, _ => CertRangeO096.export100
  | 101, _ => CertRangeO096.export101
  | 102, _ => CertRangeO096.export102
  | 103, _ => CertRangeO096.export103
  | 104, _ => CertRangeO096.export104
  | 105, _ => CertRangeO096.export105
  | 106, _ => CertRangeO096.export106
  | 107, _ => CertRangeO096.export107
  | 108, _ => CertRangeO096.export108
  | 109, _ => CertRangeO096.export109
  | 110, _ => CertRangeO096.export110
  | 111, _ => CertRangeO096.export111
  | 112, _ => CertRangeO112.export112
  | 113, _ => CertRangeO112.export113
  | 114, _ => CertRangeO112.export114
  | 115, _ => CertRangeO112.export115
  | 116, _ => CertRangeO112.export116
  | 117, _ => CertRangeO112.export117
  | 118, _ => CertRangeO112.export118
  | 119, _ => CertRangeO112.export119
  | 120, _ => CertRangeO112.export120
  | 121, _ => CertRangeO112.export121
  | 122, _ => CertRangeO112.export122
  | 123, _ => CertRangeO112.export123
  | 124, _ => CertRangeO112.export124
  | 125, _ => CertRangeO112.export125
  | 126, _ => CertRangeO112.export126
  | 127, _ => CertRangeO112.export127
  | 128, _ => CertRangeO128.export128
  | 129, _ => CertRangeO128.export129
  | 130, _ => CertRangeO128.export130
  | 131, _ => CertRangeO128.export131
  | 132, _ => CertRangeO128.export132
  | 133, _ => CertRangeO128.export133
  | 134, _ => CertRangeO128.export134
  | 135, _ => CertRangeO128.export135
  | 136, _ => CertRangeO128.export136
  | 137, _ => CertRangeO128.export137
  | 138, _ => CertRangeO128.export138
  | 139, _ => CertRangeO128.export139
  | 140, _ => CertRangeO128.export140
  | 141, _ => CertRangeO128.export141
  | 142, _ => CertRangeO128.export142
  | 143, _ => CertRangeO128.export143
  | 144, _ => CertRangeO144.export144
  | 145, _ => CertRangeO144.export145
  | 146, _ => CertRangeO144.export146
  | 147, _ => CertRangeO144.export147
  | 148, _ => CertRangeO144.export148
  | 149, _ => CertRangeO144.export149
  | 150, _ => CertRangeO144.export150
  | 151, _ => CertRangeO144.export151
  | 152, _ => CertRangeO144.export152
  | 153, _ => CertRangeO144.export153
  | 154, _ => CertRangeO144.export154
  | 155, _ => CertRangeO144.export155
  | 156, _ => CertRangeO144.export156
  | 157, _ => CertRangeO144.export157
  | 158, _ => CertRangeO144.export158
  | 159, _ => CertRangeO144.export159
  | 160, _ => CertRangeO160.export160
  | 161, _ => CertRangeO160.export161
  | 162, _ => CertRangeO160.export162
  | 163, _ => CertRangeO160.export163
  | 164, _ => CertRangeO160.export164
  | 165, _ => CertRangeO160.export165
  | 166, _ => CertRangeO160.export166
  | 167, _ => CertRangeO160.export167
  | 168, _ => CertRangeO160.export168
  | 169, _ => CertRangeO160.export169
  | 170, _ => CertRangeO160.export170
  | b+171, h => by omega

private def targetOK (n : Nat) : Bool := if n < 2 then true else witnessOK pValue qValue n

private def wBlock (b : Nat) := checkBlock targetOK 1001 8 b
private theorem wRouting : ∀ b, b ≤ 125 → wBlock b = true
  | 0, _ => CertRangeW000.export0
  | 1, _ => CertRangeW000.export1
  | 2, _ => CertRangeW000.export2
  | 3, _ => CertRangeW000.export3
  | 4, _ => CertRangeW000.export4
  | 5, _ => CertRangeW000.export5
  | 6, _ => CertRangeW000.export6
  | 7, _ => CertRangeW000.export7
  | 8, _ => CertRangeW000.export8
  | 9, _ => CertRangeW000.export9
  | 10, _ => CertRangeW000.export10
  | 11, _ => CertRangeW000.export11
  | 12, _ => CertRangeW000.export12
  | 13, _ => CertRangeW000.export13
  | 14, _ => CertRangeW000.export14
  | 15, _ => CertRangeW000.export15
  | 16, _ => CertRangeW016.export16
  | 17, _ => CertRangeW016.export17
  | 18, _ => CertRangeW016.export18
  | 19, _ => CertRangeW016.export19
  | 20, _ => CertRangeW016.export20
  | 21, _ => CertRangeW016.export21
  | 22, _ => CertRangeW016.export22
  | 23, _ => CertRangeW016.export23
  | 24, _ => CertRangeW016.export24
  | 25, _ => CertRangeW016.export25
  | 26, _ => CertRangeW016.export26
  | 27, _ => CertRangeW016.export27
  | 28, _ => CertRangeW016.export28
  | 29, _ => CertRangeW016.export29
  | 30, _ => CertRangeW016.export30
  | 31, _ => CertRangeW016.export31
  | 32, _ => CertRangeW032.export32
  | 33, _ => CertRangeW032.export33
  | 34, _ => CertRangeW032.export34
  | 35, _ => CertRangeW032.export35
  | 36, _ => CertRangeW032.export36
  | 37, _ => CertRangeW032.export37
  | 38, _ => CertRangeW032.export38
  | 39, _ => CertRangeW032.export39
  | 40, _ => CertRangeW032.export40
  | 41, _ => CertRangeW032.export41
  | 42, _ => CertRangeW032.export42
  | 43, _ => CertRangeW032.export43
  | 44, _ => CertRangeW032.export44
  | 45, _ => CertRangeW032.export45
  | 46, _ => CertRangeW032.export46
  | 47, _ => CertRangeW032.export47
  | 48, _ => CertRangeW048.export48
  | 49, _ => CertRangeW048.export49
  | 50, _ => CertRangeW048.export50
  | 51, _ => CertRangeW048.export51
  | 52, _ => CertRangeW048.export52
  | 53, _ => CertRangeW048.export53
  | 54, _ => CertRangeW048.export54
  | 55, _ => CertRangeW048.export55
  | 56, _ => CertRangeW048.export56
  | 57, _ => CertRangeW048.export57
  | 58, _ => CertRangeW048.export58
  | 59, _ => CertRangeW048.export59
  | 60, _ => CertRangeW048.export60
  | 61, _ => CertRangeW048.export61
  | 62, _ => CertRangeW048.export62
  | 63, _ => CertRangeW048.export63
  | 64, _ => CertRangeW064.export64
  | 65, _ => CertRangeW064.export65
  | 66, _ => CertRangeW064.export66
  | 67, _ => CertRangeW064.export67
  | 68, _ => CertRangeW064.export68
  | 69, _ => CertRangeW064.export69
  | 70, _ => CertRangeW064.export70
  | 71, _ => CertRangeW064.export71
  | 72, _ => CertRangeW064.export72
  | 73, _ => CertRangeW064.export73
  | 74, _ => CertRangeW064.export74
  | 75, _ => CertRangeW064.export75
  | 76, _ => CertRangeW064.export76
  | 77, _ => CertRangeW064.export77
  | 78, _ => CertRangeW064.export78
  | 79, _ => CertRangeW064.export79
  | 80, _ => CertRangeW080.export80
  | 81, _ => CertRangeW080.export81
  | 82, _ => CertRangeW080.export82
  | 83, _ => CertRangeW080.export83
  | 84, _ => CertRangeW080.export84
  | 85, _ => CertRangeW080.export85
  | 86, _ => CertRangeW080.export86
  | 87, _ => CertRangeW080.export87
  | 88, _ => CertRangeW080.export88
  | 89, _ => CertRangeW080.export89
  | 90, _ => CertRangeW080.export90
  | 91, _ => CertRangeW080.export91
  | 92, _ => CertRangeW080.export92
  | 93, _ => CertRangeW080.export93
  | 94, _ => CertRangeW080.export94
  | 95, _ => CertRangeW080.export95
  | 96, _ => CertRangeW096.export96
  | 97, _ => CertRangeW096.export97
  | 98, _ => CertRangeW096.export98
  | 99, _ => CertRangeW096.export99
  | 100, _ => CertRangeW096.export100
  | 101, _ => CertRangeW096.export101
  | 102, _ => CertRangeW096.export102
  | 103, _ => CertRangeW096.export103
  | 104, _ => CertRangeW096.export104
  | 105, _ => CertRangeW096.export105
  | 106, _ => CertRangeW096.export106
  | 107, _ => CertRangeW096.export107
  | 108, _ => CertRangeW096.export108
  | 109, _ => CertRangeW096.export109
  | 110, _ => CertRangeW096.export110
  | 111, _ => CertRangeW096.export111
  | 112, _ => CertRangeW112.export112
  | 113, _ => CertRangeW112.export113
  | 114, _ => CertRangeW112.export114
  | 115, _ => CertRangeW112.export115
  | 116, _ => CertRangeW112.export116
  | 117, _ => CertRangeW112.export117
  | 118, _ => CertRangeW112.export118
  | 119, _ => CertRangeW112.export119
  | 120, _ => CertRangeW112.export120
  | 121, _ => CertRangeW112.export121
  | 122, _ => CertRangeW112.export122
  | 123, _ => CertRangeW112.export123
  | 124, _ => CertRangeW112.export124
  | 125, _ => CertRangeW112.export125
  | b+126, h => by omega

private theorem everyFactor (i : Nat) : ByDivisors (primeValue i) := by
  apply primeValues coreLucas _ i
  exact checkBlock_sound ordinaryOK ordinaryCount 64 (by decide) oRouting

/-- All 999 values have an actual prime witness, expressed by the usual divisor criterion. -/
theorem all999 (n : Nat) (lo : 1 < n) (hi : n ≤ 1000) :
    ∃ k, 0 < k ∧ k ≤ n ∧ ByDivisors (k*pValue n*qValue n*(pValue n-qValue n)-1) := by
  have res := checkBlock_sound targetOK 1001 8 (by decide) wRouting n (by omega)
  have skip : ¬n<2 := by omega
  exact witness_from_checks _ _ _ plusByDivisors everyFactor (by simpa [targetOK,skip] using res)

end PartitionPrimeNative
