import ScoredMatrix
import TwelveScore

namespace Erdos142Interval90.CrossingMatrix.FirstEight22
open FourTermInterval FourTermInterval.Extrema
set_option maxHeartbeats 0
set_option maxRecDepth 131072

def words : List Nat := [677277092315, 786855035831, 786859164599, 797536176603, 943051181469, 943051181497, 946400265143, 976855977527]
def enc : Encoding := ⟨8,255,fun j => (if j < 22 then (if j < 11 then (if j < 5 then (if j < 2 then (if j < 1 then 255 else 207) else (if j < 3 then 214 else (if j < 4 then 57 else 255))) else (if j < 8 then (if j < 6 then 230 else (if j < 7 then 9 else 127)) else (if j < 9 then 127 else (if j < 10 then 198 else 176)))) else (if j < 16 then (if j < 13 then (if j < 12 then 185 else 0) else (if j < 14 then 0 else (if j < 15 then 137 else 0))) else (if j < 19 then (if j < 17 then 178 else (if j < 18 then 246 else 143)) else (if j < 20 then 121 else (if j < 21 then 127 else 182))))) else (if j < 33 then (if j < 27 then (if j < 24 then (if j < 23 then 77 else 73) else (if j < 25 then 192 else (if j < 26 then 48 else 6))) else (if j < 30 then (if j < 28 then 64 else (if j < 29 then 255 else 143)) else (if j < 31 then 192 else (if j < 32 then 57 else 191)))) else (if j < 39 then (if j < 36 then (if j < 34 then 182 else (if j < 35 then 71 else 121)) else (if j < 37 then 127 else (if j < 38 then 142 else 240))) else (if j < 42 then (if j < 40 then 255 else (if j < 41 then 0 else 0)) else (if j < 43 then 0 else (if j < 44 then 0 else 0))))))⟩

theorem verified : enc.verify 0 words = true := by decide +kernel
theorem population : words.all (fun w => decide (count w.testBit 0 45 = 22)) = true := by decide +kernel


private def rows0 : List (Cut enc) := [(Row.cut ⟨0,15,by decide,by decide⟩ enc 1073774593 255 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨0,16,by decide,by decide⟩ enc 4295032833 57 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨0,17,by decide,by decide⟩ enc 17180000257 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨0,18,by decide,by decide⟩ enc 68719738881 198 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨0,21,by decide,by decide⟩ enc 4398048608257 143 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨0,22,by decide,by decide⟩ enc 17592190238721 182 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨0,23,by decide,by decide⟩ enc 8388609 192 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨0,25,by decide,by decide⟩ enc 33554433 192 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨0,26,by decide,by decide⟩ enc 67108865 54 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨0,27,by decide,by decide⟩ enc 134217729 70 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨0,28,by decide,by decide⟩ enc 268435457 185 (by decide +kernel) (by decide +kernel))]

private def rows1 : List (Cut enc) := [(Row.cut ⟨1,15,by decide,by decide⟩ enc 2147549186 207 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨1,16,by decide,by decide⟩ enc 8590065666 255 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨1,17,by decide,by decide⟩ enc 34360000514 127 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨1,18,by decide,by decide⟩ enc 137439477762 176 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨1,20,by decide,by decide⟩ enc 2199025352706 178 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨1,21,by decide,by decide⟩ enc 8796097216514 121 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨1,22,by decide,by decide⟩ enc 8388610 77 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨1,23,by decide,by decide⟩ enc 16777218 16 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨1,24,by decide,by decide⟩ enc 33554434 255 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨1,25,by decide,by decide⟩ enc 67108866 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨1,26,by decide,by decide⟩ enc 134217730 71 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨1,27,by decide,by decide⟩ enc 268435458 128 (by decide +kernel) (by decide +kernel))]

private def rows2 : List (Cut enc) := [(Row.cut ⟨2,15,by decide,by decide⟩ enc 4295098372 214 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨2,16,by decide,by decide⟩ enc 17180131332 230 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨2,17,by decide,by decide⟩ enc 68720001028 127 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨2,18,by decide,by decide⟩ enc 274878955524 185 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨2,19,by decide,by decide⟩ enc 1099513724932 137 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨2,20,by decide,by decide⟩ enc 4398050705412 246 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨2,21,by decide,by decide⟩ enc 17592194433028 127 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨2,22,by decide,by decide⟩ enc 16777220 73 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨2,24,by decide,by decide⟩ enc 67108868 134 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨2,25,by decide,by decide⟩ enc 134217732 63 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨2,26,by decide,by decide⟩ enc 268435460 64 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨2,27,by decide,by decide⟩ enc 536870916 176 (by decide +kernel) (by decide +kernel))]

private def rows3 : List (Cut enc) := [(Row.cut ⟨3,14,by decide,by decide⟩ enc 2147614728 255 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨3,15,by decide,by decide⟩ enc 8590196744 57 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨3,16,by decide,by decide⟩ enc 34360262664 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨3,17,by decide,by decide⟩ enc 137440002056 198 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨3,20,by decide,by decide⟩ enc 8796101410824 143 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨3,21,by decide,by decide⟩ enc 16777224 182 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨3,22,by decide,by decide⟩ enc 33554440 192 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨3,23,by decide,by decide⟩ enc 67108872 64 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨3,25,by decide,by decide⟩ enc 268435464 54 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨3,26,by decide,by decide⟩ enc 536870920 48 (by decide +kernel) (by decide +kernel))]

private def rows4 : List (Cut enc) := [(Row.cut ⟨4,14,by decide,by decide⟩ enc 4295229456 207 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨4,15,by decide,by decide⟩ enc 17180393488 255 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨4,16,by decide,by decide⟩ enc 68720525328 127 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨4,17,by decide,by decide⟩ enc 274880004112 176 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨4,19,by decide,by decide⟩ enc 4398054899728 178 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨4,20,by decide,by decide⟩ enc 17592202821648 121 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨4,21,by decide,by decide⟩ enc 33554448 77 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨4,22,by decide,by decide⟩ enc 67108880 48 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨4,23,by decide,by decide⟩ enc 134217744 230 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨4,24,by decide,by decide⟩ enc 268435472 57 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨4,25,by decide,by decide⟩ enc 536870928 70 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨4,26,by decide,by decide⟩ enc 1073741840 136 (by decide +kernel) (by decide +kernel))]

private def rows5 : List (Cut enc) := [(Row.cut ⟨5,14,by decide,by decide⟩ enc 8590458912 214 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨5,15,by decide,by decide⟩ enc 34360786976 230 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨5,16,by decide,by decide⟩ enc 137441050656 127 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨5,17,by decide,by decide⟩ enc 549760008224 185 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨5,18,by decide,by decide⟩ enc 2199031644192 137 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨5,19,by decide,by decide⟩ enc 8796109799456 246 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨5,20,by decide,by decide⟩ enc 33554464 127 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨5,21,by decide,by decide⟩ enc 67108896 64 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨5,22,by decide,by decide⟩ enc 134217760 6 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨5,23,by decide,by decide⟩ enc 268435488 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨5,24,by decide,by decide⟩ enc 536870944 63 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨5,25,by decide,by decide⟩ enc 1073741856 48 (by decide +kernel) (by decide +kernel))]

private def rows6 : List (Cut enc) := [(Row.cut ⟨6,13,by decide,by decide⟩ enc 4295491648 255 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨6,14,by decide,by decide⟩ enc 17180917824 57 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨6,15,by decide,by decide⟩ enc 68721573952 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨6,16,by decide,by decide⟩ enc 274882101312 198 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨6,19,by decide,by decide⟩ enc 17592219598912 143 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨6,20,by decide,by decide⟩ enc 67108928 134 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨6,22,by decide,by decide⟩ enc 268435520 64 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨6,23,by decide,by decide⟩ enc 536870976 64 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨6,24,by decide,by decide⟩ enc 1073741888 134 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨6,25,by decide,by decide⟩ enc 2147483712 57 (by decide +kernel) (by decide +kernel))]

private def rows7 : List (Cut enc) := [(Row.cut ⟨7,13,by decide,by decide⟩ enc 8590983296 207 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨7,14,by decide,by decide⟩ enc 34361835648 255 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨7,15,by decide,by decide⟩ enc 137443147904 127 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨7,16,by decide,by decide⟩ enc 549764202624 176 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨7,18,by decide,by decide⟩ enc 8796126576768 178 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨7,19,by decide,by decide⟩ enc 67108992 121 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨7,20,by decide,by decide⟩ enc 134217856 68 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨7,21,by decide,by decide⟩ enc 268435584 48 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨7,22,by decide,by decide⟩ enc 536871040 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨7,23,by decide,by decide⟩ enc 1073741952 57 (by decide +kernel) (by decide +kernel))]

private def rows8 : List (Cut enc) := [(Row.cut ⟨8,13,by decide,by decide⟩ enc 17181966592 214 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨8,14,by decide,by decide⟩ enc 68723671296 230 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨8,15,by decide,by decide⟩ enc 274886295808 127 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨8,16,by decide,by decide⟩ enc 1099528405248 185 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨8,17,by decide,by decide⟩ enc 4398080065792 137 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨8,18,by decide,by decide⟩ enc 17592253153536 246 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨8,19,by decide,by decide⟩ enc 134217984 79 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨8,20,by decide,by decide⟩ enc 268435712 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨8,21,by decide,by decide⟩ enc 536871168 6 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨8,22,by decide,by decide⟩ enc 1073742080 15 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨8,23,by decide,by decide⟩ enc 2147483904 134 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨8,24,by decide,by decide⟩ enc 4294967552 57 (by decide +kernel) (by decide +kernel))]

private def rows9 : List (Cut enc) := [(Row.cut ⟨9,12,by decide,by decide⟩ enc 8592032256 255 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨9,13,by decide,by decide⟩ enc 34363933184 57 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨9,14,by decide,by decide⟩ enc 137447342592 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨9,15,by decide,by decide⟩ enc 549772591616 198 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨9,18,by decide,by decide⟩ enc 134218240 143 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨9,19,by decide,by decide⟩ enc 268435968 150 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨9,20,by decide,by decide⟩ enc 536871424 192 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨9,22,by decide,by decide⟩ enc 2147484160 64 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨9,23,by decide,by decide⟩ enc 4294967808 176 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨9,25,by decide,by decide⟩ enc 17179869696 137 (by decide +kernel) (by decide +kernel))]

private def rows10 : List (Cut enc) := [(Row.cut ⟨10,12,by decide,by decide⟩ enc 17184064512 207 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨10,13,by decide,by decide⟩ enc 68727866368 255 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨10,14,by decide,by decide⟩ enc 274894685184 127 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨10,15,by decide,by decide⟩ enc 1099545183232 176 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨10,17,by decide,by decide⟩ enc 17592320263168 178 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨10,18,by decide,by decide⟩ enc 268436480 73 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨10,19,by decide,by decide⟩ enc 536871936 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨10,20,by decide,by decide⟩ enc 1073742848 32 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨10,21,by decide,by decide⟩ enc 2147484672 127 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨10,23,by decide,by decide⟩ enc 8589935616 1 (by decide +kernel) (by decide +kernel))]

private def rows11 : List (Cut enc) := [(Row.cut ⟨11,12,by decide,by decide⟩ enc 34368129024 214 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨11,13,by decide,by decide⟩ enc 137455732736 230 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨11,14,by decide,by decide⟩ enc 549789370368 127 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨11,15,by decide,by decide⟩ enc 2199090366464 185 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨11,16,by decide,by decide⟩ enc 8796227241984 137 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨11,17,by decide,by decide⟩ enc 268437504 246 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨11,18,by decide,by decide⟩ enc 536872960 86 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨11,19,by decide,by decide⟩ enc 1073743872 73 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨11,21,by decide,by decide⟩ enc 4294969344 15 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨11,22,by decide,by decide⟩ enc 8589936640 176 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨11,24,by decide,by decide⟩ enc 34359740416 128 (by decide +kernel) (by decide +kernel))]

private def rows12 : List (Cut enc) := [(Row.cut ⟨12,11,by decide,by decide⟩ enc 17188261888 255 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨12,12,by decide,by decide⟩ enc 68736258048 57 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨12,13,by decide,by decide⟩ enc 274911465472 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨12,14,by decide,by decide⟩ enc 1099578740736 198 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨12,17,by decide,by decide⟩ enc 536875008 143 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨12,18,by decide,by decide⟩ enc 1073745920 48 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨12,19,by decide,by decide⟩ enc 2147487744 192 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨12,20,by decide,by decide⟩ enc 4294971392 64 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨12,21,by decide,by decide⟩ enc 8589938688 192 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨12,22,by decide,by decide⟩ enc 17179873280 176 (by decide +kernel) (by decide +kernel))]

private def rows13 : List (Cut enc) := [(Row.cut ⟨13,11,by decide,by decide⟩ enc 34376523776 207 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨13,12,by decide,by decide⟩ enc 137472516096 255 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨13,13,by decide,by decide⟩ enc 549822930944 127 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨13,14,by decide,by decide⟩ enc 2199157481472 176 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨13,16,by decide,by decide⟩ enc 536879104 178 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨13,17,by decide,by decide⟩ enc 1073750016 80 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨13,18,by decide,by decide⟩ enc 2147491840 77 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨13,20,by decide,by decide⟩ enc 8589942784 127 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨13,21,by decide,by decide⟩ enc 17179877376 48 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨13,23,by decide,by decide⟩ enc 68719484928 136 (by decide +kernel) (by decide +kernel))]

private def rows14 : List (Cut enc) := [(Row.cut ⟨14,11,by decide,by decide⟩ enc 68753047552 214 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨14,12,by decide,by decide⟩ enc 274945032192 230 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨14,13,by decide,by decide⟩ enc 1099645861888 127 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨14,14,by decide,by decide⟩ enc 4398314962944 185 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨14,15,by decide,by decide⟩ enc 17592722931712 137 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨14,16,by decide,by decide⟩ enc 1073758208 198 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨14,17,by decide,by decide⟩ enc 2147500032 57 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨14,18,by decide,by decide⟩ enc 4294983680 64 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨14,19,by decide,by decide⟩ enc 8589950976 6 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨14,20,by decide,by decide⟩ enc 17179885568 134 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨14,21,by decide,by decide⟩ enc 34359754752 185 (by decide +kernel) (by decide +kernel))]

private def rows15 : List (Cut enc) := [(Row.cut ⟨15,10,by decide,by decide⟩ enc 34393325568 255 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨15,11,by decide,by decide⟩ enc 137506095104 57 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨15,12,by decide,by decide⟩ enc 549890064384 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨15,13,by decide,by decide⟩ enc 2199291723776 198 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨15,16,by decide,by decide⟩ enc 2147516416 134 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨15,17,by decide,by decide⟩ enc 4295000064 182 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨15,19,by decide,by decide⟩ enc 17179901952 64 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨15,20,by decide,by decide⟩ enc 34359771136 128 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨15,22,by decide,by decide⟩ enc 137438986240 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨15,23,by decide,by decide⟩ enc 274877939712 178 (by decide +kernel) (by decide +kernel))]

private def rows16 : List (Cut enc) := [(Row.cut ⟨16,10,by decide,by decide⟩ enc 68786651136 207 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨16,11,by decide,by decide⟩ enc 275012190208 255 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨16,12,by decide,by decide⟩ enc 1099780128768 127 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨16,13,by decide,by decide⟩ enc 4398583447552 176 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨16,15,by decide,by decide⟩ enc 2147549184 130 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨16,16,by decide,by decide⟩ enc 4295032832 57 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨16,17,by decide,by decide⟩ enc 8590000128 68 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨16,18,by decide,by decide⟩ enc 17179934720 48 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨16,19,by decide,by decide⟩ enc 34359803904 198 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨16,20,by decide,by decide⟩ enc 68719542272 57 (by decide +kernel) (by decide +kernel))]

private def rows17 : List (Cut enc) := [(Row.cut ⟨17,10,by decide,by decide⟩ enc 137573302272 214 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨17,11,by decide,by decide⟩ enc 550024380416 230 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨17,12,by decide,by decide⟩ enc 2199560257536 127 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨17,13,by decide,by decide⟩ enc 8797166895104 185 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨17,14,by decide,by decide⟩ enc 2147614720 137 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨17,15,by decide,by decide⟩ enc 4295098368 214 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨17,16,by decide,by decide⟩ enc 8590065664 127 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨17,17,by decide,by decide⟩ enc 17180000256 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨17,18,by decide,by decide⟩ enc 34359869440 6 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨17,19,by decide,by decide⟩ enc 68719607808 128 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨17,21,by decide,by decide⟩ enc 274878038016 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨17,22,by decide,by decide⟩ enc 549755944960 176 (by decide +kernel) (by decide +kernel))]

private def rows18 : List (Cut enc) := [(Row.cut ⟨18,9,by decide,by decide⟩ enc 68853956608 255 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨18,10,by decide,by decide⟩ enc 275146604544 57 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨18,11,by decide,by decide⟩ enc 1100048760832 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨18,12,by decide,by decide⟩ enc 4399120515072 198 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨18,15,by decide,by decide⟩ enc 8590196736 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨18,16,by decide,by decide⟩ enc 17180131328 166 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨18,17,by decide,by decide⟩ enc 34360000512 64 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨18,18,by decide,by decide⟩ enc 68719738880 64 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨18,19,by decide,by decide⟩ enc 137439215616 128 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨18,22,by decide,by decide⟩ enc 1099511889920 246 (by decide +kernel) (by decide +kernel))]

private def rows19 : List (Cut enc) := [(Row.cut ⟨19,9,by decide,by decide⟩ enc 137707913216 207 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨19,10,by decide,by decide⟩ enc 550293209088 255 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨19,11,by decide,by decide⟩ enc 2200097521664 127 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨19,12,by decide,by decide⟩ enc 8798241030144 176 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨19,14,by decide,by decide⟩ enc 8590458880 146 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨19,15,by decide,by decide⟩ enc 17180393472 121 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨19,16,by decide,by decide⟩ enc 34360262656 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨19,17,by decide,by decide⟩ enc 68720001024 48 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨19,18,by decide,by decide⟩ enc 137439477760 176 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨19,20,by decide,by decide⟩ enc 549756338176 1 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨19,21,by decide,by decide⟩ enc 1099512152064 130 (by decide +kernel) (by decide +kernel))]

private def rows20 : List (Cut enc) := [(Row.cut ⟨20,9,by decide,by decide⟩ enc 275415826432 214 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨20,10,by decide,by decide⟩ enc 1100586418176 230 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨20,11,by decide,by decide⟩ enc 4400195043328 127 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨20,12,by decide,by decide⟩ enc 17596482060288 185 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨20,13,by decide,by decide⟩ enc 8590983168 137 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨20,14,by decide,by decide⟩ enc 17180917760 48 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨20,15,by decide,by decide⟩ enc 34360786944 102 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨20,16,by decide,by decide⟩ enc 68720525312 73 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨20,17,by decide,by decide⟩ enc 137440002048 6 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨20,18,by decide,by decide⟩ enc 274878955520 137 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨20,21,by decide,by decide⟩ enc 2199024304128 240 (by decide +kernel) (by decide +kernel))]

private def rows21 : List (Cut enc) := [(Row.cut ⟨21,8,by decide,by decide⟩ enc 137977921536 255 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨21,9,by decide,by decide⟩ enc 550831652864 57 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨21,10,by decide,by decide⟩ enc 2201172836352 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨21,11,by decide,by decide⟩ enc 8800390086656 198 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨21,14,by decide,by decide⟩ enc 34361835520 143 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨21,16,by decide,by decide⟩ enc 137441050624 64 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨21,19,by decide,by decide⟩ enc 1099513724928 128 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨21,20,by decide,by decide⟩ enc 2199025352704 50 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨21,21,by decide,by decide⟩ enc 4398048608256 143 (by decide +kernel) (by decide +kernel))]

private def rows22 : List (Cut enc) := [(Row.cut ⟨22,8,by decide,by decide⟩ enc 275955843072 207 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨22,9,by decide,by decide⟩ enc 1101663305728 255 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨22,10,by decide,by decide⟩ enc 4402345672704 127 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨22,11,by decide,by decide⟩ enc 17600780173312 176 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨22,13,by decide,by decide⟩ enc 34363932672 48 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨22,14,by decide,by decide⟩ enc 68723671040 96 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨22,15,by decide,by decide⟩ enc 137443147776 77 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨22,17,by decide,by decide⟩ enc 549760008192 185 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨22,20,by decide,by decide⟩ enc 4398050705408 134 (by decide +kernel) (by decide +kernel))]

private def rows23 : List (Cut enc) := [(Row.cut ⟨23,8,by decide,by decide⟩ enc 551911686144 214 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨23,9,by decide,by decide⟩ enc 2203326611456 230 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨23,10,by decide,by decide⟩ enc 8804691345408 127 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨23,11,by decide,by decide⟩ enc 17188257792 185 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨23,12,by decide,by decide⟩ enc 34368126976 128 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨23,13,by decide,by decide⟩ enc 68727865344 246 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨23,14,by decide,by decide⟩ enc 137447342080 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨23,15,by decide,by decide⟩ enc 274886295552 73 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨23,18,by decide,by decide⟩ enc 2199031644160 137 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨23,19,by decide,by decide⟩ enc 4398054899712 48 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨23,20,by decide,by decide⟩ enc 8796101410816 128 (by decide +kernel) (by decide +kernel))]

private def rows24 : List (Cut enc) := [(Row.cut ⟨24,7,by decide,by decide⟩ enc 277042167808 255 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨24,8,by decide,by decide⟩ enc 1103823372288 57 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨24,9,by decide,by decide⟩ enc 4406653222912 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨24,10,by decide,by decide⟩ enc 17609382690816 198 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨24,13,by decide,by decide⟩ enc 137455730688 134 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨24,14,by decide,by decide⟩ enc 274894684160 54 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨24,15,by decide,by decide⟩ enc 549772591104 192 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨24,19,by decide,by decide⟩ enc 8796109799424 118 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨24,20,by decide,by decide⟩ enc 17592202821632 121 (by decide +kernel) (by decide +kernel))]

private def rows25 : List (Cut enc) := [(Row.cut ⟨25,7,by decide,by decide⟩ enc 554084335616 207 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨25,8,by decide,by decide⟩ enc 2207646744576 255 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨25,9,by decide,by decide⟩ enc 8813306445824 127 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨25,10,by decide,by decide⟩ enc 34393292800 176 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨25,12,by decide,by decide⟩ enc 137472507904 178 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨25,13,by decide,by decide⟩ enc 274911461376 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨25,14,by decide,by decide⟩ enc 549789368320 77 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨25,15,by decide,by decide⟩ enc 1099545182208 48 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨25,17,by decide,by decide⟩ enc 4398080065536 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨25,18,by decide,by decide⟩ enc 8796126576640 2 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨25,19,by decide,by decide⟩ enc 17592219598848 142 (by decide +kernel) (by decide +kernel))]

private def rows26 : List (Cut enc) := [(Row.cut ⟨26,7,by decide,by decide⟩ enc 1108168671232 214 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨26,8,by decide,by decide⟩ enc 4415293489152 230 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨26,9,by decide,by decide⟩ enc 17626612891648 127 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨26,10,by decide,by decide⟩ enc 68786585600 137 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨26,11,by decide,by decide⟩ enc 137506062336 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨26,12,by decide,by decide⟩ enc 274945015808 230 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨26,13,by decide,by decide⟩ enc 549822922752 127 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨26,14,by decide,by decide⟩ enc 1099578736640 64 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨26,18,by decide,by decide⟩ enc 17592253153280 112 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨26,19,by decide,by decide⟩ enc 67108864 112 (by decide +kernel) (by decide +kernel))]

private def rows27 : List (Cut enc) := [(Row.cut ⟨27,6,by decide,by decide⟩ enc 558479966208 255 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨27,7,by decide,by decide⟩ enc 2216337342464 57 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨27,8,by decide,by decide⟩ enc 8830586978304 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨27,9,by decide,by decide⟩ enc 68853694464 198 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨27,12,by decide,by decide⟩ enc 549890031616 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨27,13,by decide,by decide⟩ enc 1099645845504 54 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨27,14,by decide,by decide⟩ enc 2199157473280 128 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨27,16,by decide,by decide⟩ enc 8796227239936 128 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨27,17,by decide,by decide⟩ enc 17592320262144 178 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨27,18,by decide,by decide⟩ enc 134217728 15 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨27,19,by decide,by decide⟩ enc 134217728 79 (by decide +kernel) (by decide +kernel))]

private def rows28 : List (Cut enc) := [(Row.cut ⟨28,6,by decide,by decide⟩ enc 1116959932416 207 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨28,7,by decide,by decide⟩ enc 4432674684928 255 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨28,8,by decide,by decide⟩ enc 17661173956608 127 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨28,9,by decide,by decide⟩ enc 137707388928 128 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨28,11,by decide,by decide⟩ enc 550024249344 162 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨28,12,by decide,by decide⟩ enc 1099780063232 121 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨28,13,by decide,by decide⟩ enc 2199291691008 68 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨28,14,by decide,by decide⟩ enc 4398314946560 48 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨28,17,by decide,by decide⟩ enc 268435456 70 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨28,18,by decide,by decide⟩ enc 268435456 8 (by decide +kernel) (by decide +kernel))]

private def rows29 : List (Cut enc) := [(Row.cut ⟨29,6,by decide,by decide⟩ enc 2233919864832 214 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨29,7,by decide,by decide⟩ enc 8865349369856 230 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨29,8,by decide,by decide⟩ enc 137975824384 127 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨29,9,by decide,by decide⟩ enc 275414777856 144 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨29,10,by decide,by decide⟩ enc 550292684800 137 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨29,12,by decide,by decide⟩ enc 2199560126464 127 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨29,15,by decide,by decide⟩ enc 17592722915328 137 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨29,16,by decide,by decide⟩ enc 536870912 178 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨29,17,by decide,by decide⟩ enc 536870912 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨29,18,by decide,by decide⟩ enc 536870912 80 (by decide +kernel) (by decide +kernel))]

private def rows30 : List (Cut enc) := [(Row.cut ⟨30,5,by decide,by decide⟩ enc 1134945107968 255 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨30,6,by decide,by decide⟩ enc 4467839729664 57 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨30,7,by decide,by decide⟩ enc 17730698739712 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨30,8,by decide,by decide⟩ enc 275951648768 198 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨30,11,by decide,by decide⟩ enc 2200096997376 15 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨30,12,by decide,by decide⟩ enc 4399120252928 134 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨30,13,by decide,by decide⟩ enc 8797166764032 128 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨30,16,by decide,by decide⟩ enc 1073741824 134 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨30,17,by decide,by decide⟩ enc 1073741824 80 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨30,18,by decide,by decide⟩ enc 1073741824 48 (by decide +kernel) (by decide +kernel))]

private def rows31 : List (Cut enc) := [(Row.cut ⟨31,5,by decide,by decide⟩ enc 2269890215936 207 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨31,6,by decide,by decide⟩ enc 8935679459328 255 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨31,7,by decide,by decide⟩ enc 277025390592 127 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨31,8,by decide,by decide⟩ enc 551903297536 144 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨31,11,by decide,by decide⟩ enc 4400193994752 121 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨31,14,by decide,by decide⟩ enc 2147483648 137 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨31,16,by decide,by decide⟩ enc 2147483648 6 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨31,17,by decide,by decide⟩ enc 2147483648 8 (by decide +kernel) (by decide +kernel))]

private def rows32 : List (Cut enc) := [(Row.cut ⟨32,5,by decide,by decide⟩ enc 4539780431872 214 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨32,6,by decide,by decide⟩ enc 17871358918656 230 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨32,7,by decide,by decide⟩ enc 554050781184 79 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨32,8,by decide,by decide⟩ enc 1103806595072 57 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨32,9,by decide,by decide⟩ enc 2203318222848 128 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨32,10,by decide,by decide⟩ enc 4402341478400 118 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨32,11,by decide,by decide⟩ enc 8800387989504 70 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨32,12,by decide,by decide⟩ enc 17596481011712 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨32,15,by decide,by decide⟩ enc 4294967296 150 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨32,16,by decide,by decide⟩ enc 4294967296 57 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨32,17,by decide,by decide⟩ enc 4294967296 176 (by decide +kernel) (by decide +kernel))]

private def rows33 : List (Cut enc) := [(Row.cut ⟨33,4,by decide,by decide⟩ enc 2345052143616 255 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨33,5,by decide,by decide⟩ enc 9079560863744 57 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨33,6,by decide,by decide⟩ enc 558345748480 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨33,7,by decide,by decide⟩ enc 1108101562368 198 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨33,10,by decide,by decide⟩ enc 8804682956800 15 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨33,11,by decide,by decide⟩ enc 17600775979008 176 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨33,14,by decide,by decide⟩ enc 8589934592 128 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨33,16,by decide,by decide⟩ enc 8589934592 127 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨33,17,by decide,by decide⟩ enc 8589934592 68 (by decide +kernel) (by decide +kernel))]

private def rows34 : List (Cut enc) := [(Row.cut ⟨34,4,by decide,by decide⟩ enc 4690104287232 207 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨34,5,by decide,by decide⟩ enc 18159121727488 255 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨34,6,by decide,by decide⟩ enc 1116691496960 79 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨34,7,by decide,by decide⟩ enc 2216203124736 48 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨34,9,by decide,by decide⟩ enc 8813272891392 50 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨34,10,by decide,by decide⟩ enc 17609365913600 64 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨34,11,by decide,by decide⟩ enc 17179869184 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨34,14,by decide,by decide⟩ enc 17179869184 48 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨34,15,by decide,by decide⟩ enc 17179869184 65 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨34,16,by decide,by decide⟩ enc 17179869184 134 (by decide +kernel) (by decide +kernel))]

private def rows35 : List (Cut enc) := [(Row.cut ⟨35,4,by decide,by decide⟩ enc 9380208574464 214 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨35,5,by decide,by decide⟩ enc 1133871366144 230 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨35,6,by decide,by decide⟩ enc 2233382993920 86 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨35,7,by decide,by decide⟩ enc 4432406249472 185 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨35,8,by decide,by decide⟩ enc 8830452760576 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨35,9,by decide,by decide⟩ enc 17626545782784 118 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨35,10,by decide,by decide⟩ enc 34359738368 48 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨35,14,by decide,by decide⟩ enc 34359738368 143 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨35,15,by decide,by decide⟩ enc 34359738368 96 (by decide +kernel) (by decide +kernel))]

private def rows36 : List (Cut enc) := [(Row.cut ⟨36,3,by decide,by decide⟩ enc 5016521801728 255 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨36,4,by decide,by decide⟩ enc 18760417148928 57 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨36,5,by decide,by decide⟩ enc 2267742732288 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨36,9,by decide,by decide⟩ enc 68719476736 134 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨36,10,by decide,by decide⟩ enc 68719476736 128 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨36,13,by decide,by decide⟩ enc 68719476736 192 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨36,14,by decide,by decide⟩ enc 68719476736 32 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨36,16,by decide,by decide⟩ enc 68719476736 73 (by decide +kernel) (by decide +kernel))]

private def rows37 : List (Cut enc) := [(Row.cut ⟨37,3,by decide,by decide⟩ enc 10033043603456 207 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨37,4,by decide,by decide⟩ enc 2336462209024 255 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨37,5,by decide,by decide⟩ enc 4535485464576 86 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨37,6,by decide,by decide⟩ enc 8933531975680 176 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨37,8,by decide,by decide⟩ enc 137438953472 50 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨37,12,by decide,by decide⟩ enc 137438953472 178 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨37,14,by decide,by decide⟩ enc 137438953472 1 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨37,15,by decide,by decide⟩ enc 137438953472 12 (by decide +kernel) (by decide +kernel))]

private def rows38 : List (Cut enc) := [(Row.cut ⟨38,3,by decide,by decide⟩ enc 20066087206912 214 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨38,4,by decide,by decide⟩ enc 4672924418048 198 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨38,5,by decide,by decide⟩ enc 9070970929152 57 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨38,6,by decide,by decide⟩ enc 17867063951360 160 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨38,7,by decide,by decide⟩ enc 274877906944 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨38,8,by decide,by decide⟩ enc 274877906944 198 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨38,9,by decide,by decide⟩ enc 274877906944 16 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨38,12,by decide,by decide⟩ enc 274877906944 134 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨38,13,by decide,by decide⟩ enc 274877906944 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨38,14,by decide,by decide⟩ enc 274877906944 48 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨38,15,by decide,by decide⟩ enc 274877906944 64 (by decide +kernel) (by decide +kernel))]

private def rows39 : List (Cut enc) := [(Row.cut ⟨39,2,by decide,by decide⟩ enc 11544872091648 255 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨39,3,by decide,by decide⟩ enc 4947802324992 57 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨39,5,by decide,by decide⟩ enc 18141941858304 198 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨39,8,by decide,by decide⟩ enc 549755813888 128 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨39,10,by decide,by decide⟩ enc 549755813888 128 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨39,13,by decide,by decide⟩ enc 549755813888 54 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨39,14,by decide,by decide⟩ enc 549755813888 77 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨39,15,by decide,by decide⟩ enc 549755813888 192 (by decide +kernel) (by decide +kernel))]

private def rows40 : List (Cut enc) := [(Row.cut ⟨40,2,by decide,by decide⟩ enc 23089744183296 207 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨40,3,by decide,by decide⟩ enc 9895604649984 207 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨40,4,by decide,by decide⟩ enc 18691697672192 57 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨40,5,by decide,by decide⟩ enc 1099511627776 160 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨40,7,by decide,by decide⟩ enc 1099511627776 130 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨40,8,by decide,by decide⟩ enc 1099511627776 57 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨40,12,by decide,by decide⟩ enc 1099511627776 57 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨40,13,by decide,by decide⟩ enc 1099511627776 6 (by decide +kernel) (by decide +kernel))]

private def rows41 : List (Cut enc) := [(Row.cut ⟨41,2,by decide,by decide⟩ enc 10995116277760 214 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨41,3,by decide,by decide⟩ enc 19791209299968 198 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨41,4,by decide,by decide⟩ enc 2199023255552 127 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨41,5,by decide,by decide⟩ enc 2199023255552 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨41,7,by decide,by decide⟩ enc 2199023255552 48 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨41,11,by decide,by decide⟩ enc 2199023255552 15 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨41,12,by decide,by decide⟩ enc 2199023255552 63 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨41,13,by decide,by decide⟩ enc 2199023255552 64 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨41,14,by decide,by decide⟩ enc 2199023255552 128 (by decide +kernel) (by decide +kernel))]

private def rows42 : List (Cut enc) := [(Row.cut ⟨42,1,by decide,by decide⟩ enc 30786325577728 255 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨42,2,by decide,by decide⟩ enc 21990232555520 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨42,3,by decide,by decide⟩ enc 4398046511104 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨42,4,by decide,by decide⟩ enc 4398046511104 198 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨42,7,by decide,by decide⟩ enc 4398046511104 137 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨42,10,by decide,by decide⟩ enc 4398046511104 64 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨42,11,by decide,by decide⟩ enc 4398046511104 64 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨42,12,by decide,by decide⟩ enc 4398046511104 134 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨42,14,by decide,by decide⟩ enc 4398046511104 48 (by decide +kernel) (by decide +kernel))]

private def rows43 : List (Cut enc) := [(Row.cut ⟨43,1,by decide,by decide⟩ enc 26388279066624 207 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨43,2,by decide,by decide⟩ enc 8796093022208 214 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨43,3,by decide,by decide⟩ enc 8796093022208 79 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨43,6,by decide,by decide⟩ enc 8796093022208 176 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨43,8,by decide,by decide⟩ enc 8796093022208 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨43,9,by decide,by decide⟩ enc 8796093022208 48 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨43,10,by decide,by decide⟩ enc 8796093022208 15 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨43,13,by decide,by decide⟩ enc 8796093022208 128 (by decide +kernel) (by decide +kernel))]

private def rows44 : List (Cut enc) := [(Row.cut ⟨44,1,by decide,by decide⟩ enc 17592186044416 198 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨44,3,by decide,by decide⟩ enc 17592186044416 70 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨44,4,by decide,by decide⟩ enc 17592186044416 57 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨44,5,by decide,by decide⟩ enc 17592186044416 128 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨44,6,by decide,by decide⟩ enc 17592186044416 160 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨44,9,by decide,by decide⟩ enc 17592186044416 6 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨44,11,by decide,by decide⟩ enc 17592186044416 176 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨44,12,by decide,by decide⟩ enc 17592186044416 9 (by decide +kernel) (by decide +kernel))]

def rows (j : Nat) : List (Cut enc) := if j < 45 then (if j < 22 then (if j < 11 then (if j < 5 then (if j < 2 then (if j < 1 then rows0 else rows1) else (if j < 3 then rows2 else (if j < 4 then rows3 else rows4))) else (if j < 8 then (if j < 6 then rows5 else (if j < 7 then rows6 else rows7)) else (if j < 9 then rows8 else (if j < 10 then rows9 else rows10)))) else (if j < 16 then (if j < 13 then (if j < 12 then rows11 else rows12) else (if j < 14 then rows13 else (if j < 15 then rows14 else rows15))) else (if j < 19 then (if j < 17 then rows16 else (if j < 18 then rows17 else rows18)) else (if j < 20 then rows19 else (if j < 21 then rows20 else rows21))))) else (if j < 33 then (if j < 27 then (if j < 24 then (if j < 23 then rows22 else rows23) else (if j < 25 then rows24 else (if j < 26 then rows25 else rows26))) else (if j < 30 then (if j < 28 then rows27 else (if j < 29 then rows28 else rows29)) else (if j < 31 then rows30 else (if j < 32 then rows31 else rows32)))) else (if j < 39 then (if j < 36 then (if j < 34 then rows33 else (if j < 35 then rows34 else rows35)) else (if j < 37 then rows36 else (if j < 38 then rows37 else rows38))) else (if j < 42 then (if j < 40 then rows39 else (if j < 41 then rows40 else rows41)) else (if j < 43 then rows42 else (if j < 44 then rows43 else rows44)))))) else []
theorem closed : search TwelveScore.weight enc rows 45 0 0 19 enc.domain true = false := by decide +kernel
theorem original {s : Nat → Bool} (free : Free s 90) (member : mask s 45 45 ∈ words) : count s 0 90 ≤ 40 := by
  have rep := Encoding.represents (enc.of_verified words 0 verified member)
  have left := search_upper free TwelveScore.weight TwelveScore.valid enc rows rep 19 closed
  have card := of_decide_eq_true (List.all_eq_true.mp population _ member)
  rw [← right_population s] at card
  have both : count s 0 90 = count s 0 45 + count s 45 45 := count_append s 0 45 45
  omega

end Erdos142Interval90.CrossingMatrix.FirstEight22
