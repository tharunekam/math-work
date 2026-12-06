import ScoredMatrix
import TwelveScore

namespace Erdos142Interval90.CrossingMatrix.FirstEight21
open FourTermInterval FourTermInterval.Extrema
set_option maxHeartbeats 0
set_option maxRecDepth 131072

def words : List Nat := [84659766199, 117881397687, 127521278427, 127642862519, 127644667321, 127644926903, 169319532398, 186586629047]
def enc : Encoding := ⟨8,255,fun j => (if j < 22 then (if j < 11 then (if j < 5 then (if j < 2 then (if j < 1 then 191 else 239) else (if j < 3 then 235 else (if j < 4 then 84 else 191))) else (if j < 8 then (if j < 6 then 251 else (if j < 7 then 68 else 191)) else (if j < 9 then 255 else (if j < 10 then 233 else 80)))) else (if j < 16 then (if j < 13 then (if j < 12 then 20 else 0) else (if j < 14 then 2 else (if j < 15 then 6 else 9))) else (if j < 19 then (if j < 17 then 123 else (if j < 18 then 250 else 151)) else (if j < 20 then 237 else (if j < 21 then 125 else 240))))) else (if j < 33 then (if j < 27 then (if j < 24 then (if j < 23 then 134 else 4) else (if j < 25 then 128 else (if j < 26 then 3 else 65))) else (if j < 30 then (if j < 28 then 120 else (if j < 29 then 191 else 255)) else (if j < 31 then 194 else (if j < 32 then 61 else 255)))) else (if j < 39 then (if j < 36 then (if j < 34 then 195 else (if j < 35 then 124 else 190)) else (if j < 37 then 63 else (if j < 38 then 192 else 0))) else (if j < 42 then (if j < 40 then 0 else (if j < 41 then 0 else 0)) else (if j < 43 then 0 else (if j < 44 then 0 else 0))))))⟩

theorem verified : enc.verify 0 words = true := by decide +kernel
theorem population : words.all (fun w => decide (count w.testBit 0 45 = 21)) = true := by decide +kernel


private def rows0 : List (Cut enc) := [(Row.cut ⟨0,15,by decide,by decide⟩ enc 1073774593 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨0,16,by decide,by decide⟩ enc 4295032833 84 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨0,17,by decide,by decide⟩ enc 17180000257 68 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨0,18,by decide,by decide⟩ enc 68719738881 233 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨0,20,by decide,by decide⟩ enc 1099512676353 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨0,21,by decide,by decide⟩ enc 4398048608257 151 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨0,22,by decide,by decide⟩ enc 17592190238721 240 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨0,23,by decide,by decide⟩ enc 8388609 128 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨0,24,by decide,by decide⟩ enc 16777217 80 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨0,25,by decide,by decide⟩ enc 33554433 194 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨0,26,by decide,by decide⟩ enc 67108865 131 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨0,27,by decide,by decide⟩ enc 134217729 41 (by decide +kernel) (by decide +kernel))]

private def rows1 : List (Cut enc) := [(Row.cut ⟨1,15,by decide,by decide⟩ enc 2147549186 239 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨1,16,by decide,by decide⟩ enc 8590065666 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨1,17,by decide,by decide⟩ enc 34360000514 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨1,18,by decide,by decide⟩ enc 137439477762 80 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨1,19,by decide,by decide⟩ enc 549756862466 2 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨1,20,by decide,by decide⟩ enc 2199025352706 123 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨1,21,by decide,by decide⟩ enc 8796097216514 237 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨1,22,by decide,by decide⟩ enc 8388610 134 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨1,23,by decide,by decide⟩ enc 16777218 3 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨1,24,by decide,by decide⟩ enc 33554434 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨1,25,by decide,by decide⟩ enc 67108866 4 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨1,26,by decide,by decide⟩ enc 134217730 124 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨1,27,by decide,by decide⟩ enc 268435458 64 (by decide +kernel) (by decide +kernel))]

private def rows2 : List (Cut enc) := [(Row.cut ⟨2,15,by decide,by decide⟩ enc 4295098372 235 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨2,16,by decide,by decide⟩ enc 17180131332 251 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨2,17,by decide,by decide⟩ enc 68720001028 255 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨2,18,by decide,by decide⟩ enc 274878955524 20 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨2,19,by decide,by decide⟩ enc 1099513724932 6 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨2,20,by decide,by decide⟩ enc 4398050705412 250 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨2,21,by decide,by decide⟩ enc 17592194433028 125 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨2,22,by decide,by decide⟩ enc 16777220 4 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨2,23,by decide,by decide⟩ enc 33554436 64 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨2,24,by decide,by decide⟩ enc 67108868 251 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨2,25,by decide,by decide⟩ enc 134217732 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨2,26,by decide,by decide⟩ enc 268435460 168 (by decide +kernel) (by decide +kernel))]

private def rows3 : List (Cut enc) := [(Row.cut ⟨3,14,by decide,by decide⟩ enc 2147614728 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨3,15,by decide,by decide⟩ enc 8590196744 84 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨3,16,by decide,by decide⟩ enc 34360262664 68 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨3,17,by decide,by decide⟩ enc 137440002056 233 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨3,19,by decide,by decide⟩ enc 2199027449864 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨3,20,by decide,by decide⟩ enc 8796101410824 151 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨3,21,by decide,by decide⟩ enc 16777224 176 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨3,22,by decide,by decide⟩ enc 33554440 128 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨3,23,by decide,by decide⟩ enc 67108872 56 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨3,24,by decide,by decide⟩ enc 134217736 64 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨3,25,by decide,by decide⟩ enc 268435464 195 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨3,26,by decide,by decide⟩ enc 536870920 16 (by decide +kernel) (by decide +kernel))]

private def rows4 : List (Cut enc) := [(Row.cut ⟨4,14,by decide,by decide⟩ enc 4295229456 239 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨4,15,by decide,by decide⟩ enc 17180393488 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨4,16,by decide,by decide⟩ enc 68720525328 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨4,17,by decide,by decide⟩ enc 274880004112 80 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨4,18,by decide,by decide⟩ enc 1099515822096 2 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨4,19,by decide,by decide⟩ enc 4398054899728 123 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨4,20,by decide,by decide⟩ enc 17592202821648 237 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨4,21,by decide,by decide⟩ enc 33554448 134 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨4,23,by decide,by decide⟩ enc 134217744 187 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨4,24,by decide,by decide⟩ enc 268435472 61 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨4,25,by decide,by decide⟩ enc 536870928 104 (by decide +kernel) (by decide +kernel))]

private def rows5 : List (Cut enc) := [(Row.cut ⟨5,14,by decide,by decide⟩ enc 8590458912 235 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨5,15,by decide,by decide⟩ enc 34360786976 251 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨5,16,by decide,by decide⟩ enc 137441050656 255 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨5,17,by decide,by decide⟩ enc 549760008224 20 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨5,18,by decide,by decide⟩ enc 2199031644192 6 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨5,19,by decide,by decide⟩ enc 8796109799456 250 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨5,20,by decide,by decide⟩ enc 33554464 61 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨5,22,by decide,by decide⟩ enc 134217760 1 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨5,23,by decide,by decide⟩ enc 268435488 68 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨5,24,by decide,by decide⟩ enc 536870944 255 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨5,25,by decide,by decide⟩ enc 1073741856 16 (by decide +kernel) (by decide +kernel))]

private def rows6 : List (Cut enc) := [(Row.cut ⟨6,13,by decide,by decide⟩ enc 4295491648 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨6,14,by decide,by decide⟩ enc 17180917824 84 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨6,15,by decide,by decide⟩ enc 68721573952 68 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨6,16,by decide,by decide⟩ enc 274882101312 233 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨6,18,by decide,by decide⟩ enc 4398063288384 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨6,19,by decide,by decide⟩ enc 17592219598912 151 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨6,20,by decide,by decide⟩ enc 67108928 224 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨6,22,by decide,by decide⟩ enc 268435520 120 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨6,23,by decide,by decide⟩ enc 536870976 130 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨6,24,by decide,by decide⟩ enc 1073741888 193 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨6,25,by decide,by decide⟩ enc 2147483712 20 (by decide +kernel) (by decide +kernel))]

private def rows7 : List (Cut enc) := [(Row.cut ⟨7,13,by decide,by decide⟩ enc 8590983296 239 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨7,14,by decide,by decide⟩ enc 34361835648 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨7,15,by decide,by decide⟩ enc 137443147904 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨7,16,by decide,by decide⟩ enc 549764202624 80 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨7,17,by decide,by decide⟩ enc 2199040032896 2 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨7,18,by decide,by decide⟩ enc 8796126576768 123 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨7,19,by decide,by decide⟩ enc 67108992 173 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨7,20,by decide,by decide⟩ enc 134217856 130 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨7,21,by decide,by decide⟩ enc 268435584 3 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨7,22,by decide,by decide⟩ enc 536871040 4 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨7,23,by decide,by decide⟩ enc 1073741952 61 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨7,24,by decide,by decide⟩ enc 2147483776 80 (by decide +kernel) (by decide +kernel))]

private def rows8 : List (Cut enc) := [(Row.cut ⟨8,13,by decide,by decide⟩ enc 17181966592 235 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨8,14,by decide,by decide⟩ enc 68723671296 251 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨8,15,by decide,by decide⟩ enc 274886295808 255 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨8,16,by decide,by decide⟩ enc 1099528405248 20 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨8,17,by decide,by decide⟩ enc 4398080065792 6 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨8,18,by decide,by decide⟩ enc 17592253153536 250 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨8,19,by decide,by decide⟩ enc 134217984 109 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨8,20,by decide,by decide⟩ enc 268435712 4 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨8,21,by decide,by decide⟩ enc 536871168 65 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨8,22,by decide,by decide⟩ enc 1073742080 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨8,23,by decide,by decide⟩ enc 2147483904 233 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨8,24,by decide,by decide⟩ enc 4294967552 20 (by decide +kernel) (by decide +kernel))]

private def rows9 : List (Cut enc) := [(Row.cut ⟨9,12,by decide,by decide⟩ enc 8592032256 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨9,13,by decide,by decide⟩ enc 34363933184 84 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨9,14,by decide,by decide⟩ enc 137447342592 68 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨9,15,by decide,by decide⟩ enc 549772591616 233 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨9,17,by decide,by decide⟩ enc 8796160131584 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨9,18,by decide,by decide⟩ enc 134218240 151 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨9,19,by decide,by decide⟩ enc 268435968 224 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨9,20,by decide,by decide⟩ enc 536871424 128 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨9,21,by decide,by decide⟩ enc 1073742336 64 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨9,22,by decide,by decide⟩ enc 2147484160 194 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨9,23,by decide,by decide⟩ enc 4294967808 64 (by decide +kernel) (by decide +kernel))]

private def rows10 : List (Cut enc) := [(Row.cut ⟨10,12,by decide,by decide⟩ enc 17184064512 239 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨10,13,by decide,by decide⟩ enc 68727866368 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨10,14,by decide,by decide⟩ enc 274894685184 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨10,15,by decide,by decide⟩ enc 1099545183232 80 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨10,16,by decide,by decide⟩ enc 4398113620992 2 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨10,17,by decide,by decide⟩ enc 17592320263168 123 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨10,18,by decide,by decide⟩ enc 268436480 237 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨10,19,by decide,by decide⟩ enc 536871936 4 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨10,20,by decide,by decide⟩ enc 1073742848 3 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨10,21,by decide,by decide⟩ enc 2147484672 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨10,22,by decide,by decide⟩ enc 4294968320 41 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨10,23,by decide,by decide⟩ enc 8589935616 20 (by decide +kernel) (by decide +kernel))]

private def rows11 : List (Cut enc) := [(Row.cut ⟨11,12,by decide,by decide⟩ enc 34368129024 235 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨11,13,by decide,by decide⟩ enc 137455732736 251 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨11,14,by decide,by decide⟩ enc 549789370368 255 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨11,15,by decide,by decide⟩ enc 2199090366464 20 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨11,16,by decide,by decide⟩ enc 8796227241984 6 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨11,17,by decide,by decide⟩ enc 268437504 186 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨11,18,by decide,by decide⟩ enc 536872960 105 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨11,19,by decide,by decide⟩ enc 1073743872 4 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨11,20,by decide,by decide⟩ enc 2147485696 64 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨11,21,by decide,by decide⟩ enc 4294969344 255 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨11,22,by decide,by decide⟩ enc 8589936640 80 (by decide +kernel) (by decide +kernel))]

private def rows12 : List (Cut enc) := [(Row.cut ⟨12,11,by decide,by decide⟩ enc 17188261888 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨12,12,by decide,by decide⟩ enc 68736258048 84 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨12,13,by decide,by decide⟩ enc 274911465472 68 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨12,14,by decide,by decide⟩ enc 1099578740736 233 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨12,16,by decide,by decide⟩ enc 17592454483968 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨12,17,by decide,by decide⟩ enc 536875008 135 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨12,18,by decide,by decide⟩ enc 1073745920 80 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨12,19,by decide,by decide⟩ enc 2147487744 128 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨12,20,by decide,by decide⟩ enc 4294971392 56 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨12,21,by decide,by decide⟩ enc 8589938688 192 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨12,23,by decide,by decide⟩ enc 34359742464 2 (by decide +kernel) (by decide +kernel))]

private def rows13 : List (Cut enc) := [(Row.cut ⟨13,11,by decide,by decide⟩ enc 34376523776 239 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨13,12,by decide,by decide⟩ enc 137472516096 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨13,13,by decide,by decide⟩ enc 549822930944 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨13,14,by decide,by decide⟩ enc 2199157481472 80 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨13,15,by decide,by decide⟩ enc 8796361465856 2 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨13,16,by decide,by decide⟩ enc 536879104 59 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨13,17,by decide,by decide⟩ enc 1073750016 233 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨13,18,by decide,by decide⟩ enc 2147491840 134 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨13,20,by decide,by decide⟩ enc 8589942784 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨13,21,by decide,by decide⟩ enc 17179877376 16 (by decide +kernel) (by decide +kernel))]

private def rows14 : List (Cut enc) := [(Row.cut ⟨14,11,by decide,by decide⟩ enc 68753047552 235 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨14,12,by decide,by decide⟩ enc 274945032192 251 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨14,13,by decide,by decide⟩ enc 1099645861888 255 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨14,14,by decide,by decide⟩ enc 4398314962944 20 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨14,15,by decide,by decide⟩ enc 17592722931712 6 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨14,16,by decide,by decide⟩ enc 1073758208 234 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨14,17,by decide,by decide⟩ enc 2147500032 84 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨14,19,by decide,by decide⟩ enc 8589950976 1 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨14,20,by decide,by decide⟩ enc 17179885568 233 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨14,21,by decide,by decide⟩ enc 34359754752 20 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨14,22,by decide,by decide⟩ enc 68719493120 2 (by decide +kernel) (by decide +kernel))]

private def rows15 : List (Cut enc) := [(Row.cut ⟨15,10,by decide,by decide⟩ enc 34393325568 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨15,11,by decide,by decide⟩ enc 137506095104 84 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨15,12,by decide,by decide⟩ enc 549890064384 68 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨15,13,by decide,by decide⟩ enc 2199291723776 233 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨15,15,by decide,by decide⟩ enc 1073774592 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨15,16,by decide,by decide⟩ enc 2147516416 131 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨15,17,by decide,by decide⟩ enc 4295000064 176 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨15,19,by decide,by decide⟩ enc 17179901952 120 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨15,20,by decide,by decide⟩ enc 34359771136 64 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨15,22,by decide,by decide⟩ enc 137438986240 6 (by decide +kernel) (by decide +kernel))]

private def rows16 : List (Cut enc) := [(Row.cut ⟨16,10,by decide,by decide⟩ enc 68786651136 239 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨16,11,by decide,by decide⟩ enc 275012190208 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨16,12,by decide,by decide⟩ enc 1099780128768 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨16,13,by decide,by decide⟩ enc 4398583447552 80 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨16,14,by decide,by decide⟩ enc 17593259851776 2 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨16,15,by decide,by decide⟩ enc 2147549184 107 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨16,16,by decide,by decide⟩ enc 4295032832 68 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨16,17,by decide,by decide⟩ enc 8590000128 130 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨16,18,by decide,by decide⟩ enc 17179934720 3 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨16,19,by decide,by decide⟩ enc 34359803904 169 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨16,20,by decide,by decide⟩ enc 68719542272 20 (by decide +kernel) (by decide +kernel))]

private def rows17 : List (Cut enc) := [(Row.cut ⟨17,10,by decide,by decide⟩ enc 137573302272 235 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨17,11,by decide,by decide⟩ enc 550024380416 251 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨17,12,by decide,by decide⟩ enc 2199560257536 255 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨17,13,by decide,by decide⟩ enc 8797166895104 20 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨17,14,by decide,by decide⟩ enc 2147614720 6 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨17,15,by decide,by decide⟩ enc 4295098368 234 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨17,16,by decide,by decide⟩ enc 8590065664 61 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨17,17,by decide,by decide⟩ enc 17180000256 4 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨17,18,by decide,by decide⟩ enc 34359869440 65 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨17,19,by decide,by decide⟩ enc 68719607808 80 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨17,21,by decide,by decide⟩ enc 274878038016 6 (by decide +kernel) (by decide +kernel))]

private def rows18 : List (Cut enc) := [(Row.cut ⟨18,9,by decide,by decide⟩ enc 68853956608 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨18,10,by decide,by decide⟩ enc 275146604544 84 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨18,11,by decide,by decide⟩ enc 1100048760832 68 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨18,12,by decide,by decide⟩ enc 4399120515072 233 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨18,14,by decide,by decide⟩ enc 4295229440 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨18,15,by decide,by decide⟩ enc 8590196736 20 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨18,16,by decide,by decide⟩ enc 17180131328 240 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨18,17,by decide,by decide⟩ enc 34360000512 128 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨18,18,by decide,by decide⟩ enc 68719738880 104 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨18,20,by decide,by decide⟩ enc 274878169088 2 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨18,21,by decide,by decide⟩ enc 549756076032 9 (by decide +kernel) (by decide +kernel))]

private def rows19 : List (Cut enc) := [(Row.cut ⟨19,9,by decide,by decide⟩ enc 137707913216 239 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨19,10,by decide,by decide⟩ enc 550293209088 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨19,11,by decide,by decide⟩ enc 2200097521664 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨19,12,by decide,by decide⟩ enc 8798241030144 80 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨19,13,by decide,by decide⟩ enc 4295491584 2 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨19,14,by decide,by decide⟩ enc 8590458880 107 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨19,15,by decide,by decide⟩ enc 17180393472 173 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨19,16,by decide,by decide⟩ enc 34360262656 4 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨19,17,by decide,by decide⟩ enc 68720001024 3 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨19,18,by decide,by decide⟩ enc 137439477760 16 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨19,20,by decide,by decide⟩ enc 549756338176 4 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨19,21,by decide,by decide⟩ enc 1099512152064 64 (by decide +kernel) (by decide +kernel))]

private def rows20 : List (Cut enc) := [(Row.cut ⟨20,9,by decide,by decide⟩ enc 275415826432 235 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨20,10,by decide,by decide⟩ enc 1100586418176 251 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨20,11,by decide,by decide⟩ enc 4400195043328 255 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨20,12,by decide,by decide⟩ enc 17596482060288 20 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨20,13,by decide,by decide⟩ enc 8590983168 6 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨20,14,by decide,by decide⟩ enc 17180917760 80 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨20,15,by decide,by decide⟩ enc 34360786944 121 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨20,16,by decide,by decide⟩ enc 68720525312 4 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨20,17,by decide,by decide⟩ enc 137440002048 65 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨20,18,by decide,by decide⟩ enc 274878955520 20 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨20,19,by decide,by decide⟩ enc 549756862464 2 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨20,20,by decide,by decide⟩ enc 1099512676352 8 (by decide +kernel) (by decide +kernel))]

private def rows21 : List (Cut enc) := [(Row.cut ⟨21,8,by decide,by decide⟩ enc 137977921536 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨21,9,by decide,by decide⟩ enc 550831652864 84 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨21,10,by decide,by decide⟩ enc 2201172836352 68 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨21,11,by decide,by decide⟩ enc 8800390086656 233 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨21,13,by decide,by decide⟩ enc 17181966336 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨21,14,by decide,by decide⟩ enc 34361835520 151 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨21,15,by decide,by decide⟩ enc 68721573888 64 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨21,16,by decide,by decide⟩ enc 137441050624 128 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨21,17,by decide,by decide⟩ enc 274880004096 80 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨21,19,by decide,by decide⟩ enc 1099513724928 2 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨21,20,by decide,by decide⟩ enc 2199025352704 59 (by decide +kernel) (by decide +kernel))]

private def rows22 : List (Cut enc) := [(Row.cut ⟨22,8,by decide,by decide⟩ enc 275955843072 239 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨22,9,by decide,by decide⟩ enc 1101663305728 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨22,10,by decide,by decide⟩ enc 4402345672704 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨22,11,by decide,by decide⟩ enc 17600780173312 80 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨22,12,by decide,by decide⟩ enc 17184063488 2 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨22,13,by decide,by decide⟩ enc 34363932672 80 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨22,14,by decide,by decide⟩ enc 68723671040 233 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨22,15,by decide,by decide⟩ enc 137443147776 134 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨22,16,by decide,by decide⟩ enc 274882101248 1 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨22,17,by decide,by decide⟩ enc 549760008192 20 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨22,19,by decide,by decide⟩ enc 2199027449856 8 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨22,20,by decide,by decide⟩ enc 4398050705408 192 (by decide +kernel) (by decide +kernel))]

private def rows23 : List (Cut enc) := [(Row.cut ⟨23,8,by decide,by decide⟩ enc 551911686144 235 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨23,9,by decide,by decide⟩ enc 2203326611456 251 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨23,10,by decide,by decide⟩ enc 8804691345408 255 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨23,11,by decide,by decide⟩ enc 17188257792 20 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨23,12,by decide,by decide⟩ enc 34368126976 2 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨23,13,by decide,by decide⟩ enc 68727865344 186 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨23,14,by decide,by decide⟩ enc 137447342080 68 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨23,15,by decide,by decide⟩ enc 274886295552 4 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨23,16,by decide,by decide⟩ enc 549764202496 64 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨23,18,by decide,by decide⟩ enc 2199031644160 6 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨23,19,by decide,by decide⟩ enc 4398054899712 58 (by decide +kernel) (by decide +kernel))]

private def rows24 : List (Cut enc) := [(Row.cut ⟨24,7,by decide,by decide⟩ enc 277042167808 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨24,8,by decide,by decide⟩ enc 1103823372288 84 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨24,9,by decide,by decide⟩ enc 4406653222912 68 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨24,10,by decide,by decide⟩ enc 17609382690816 233 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨24,13,by decide,by decide⟩ enc 137455730688 147 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨24,14,by decide,by decide⟩ enc 274894684160 176 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨24,15,by decide,by decide⟩ enc 549772591104 128 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨24,16,by decide,by decide⟩ enc 1099528404992 16 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨24,17,by decide,by decide⟩ enc 2199040032768 2 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨24,18,by decide,by decide⟩ enc 4398063288320 1 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨24,19,by decide,by decide⟩ enc 8796109799424 58 (by decide +kernel) (by decide +kernel))]

private def rows25 : List (Cut enc) := [(Row.cut ⟨25,7,by decide,by decide⟩ enc 554084335616 239 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨25,8,by decide,by decide⟩ enc 2207646744576 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨25,9,by decide,by decide⟩ enc 8813306445824 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨25,10,by decide,by decide⟩ enc 34393292800 16 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨25,11,by decide,by decide⟩ enc 68753031168 2 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨25,12,by decide,by decide⟩ enc 137472507904 59 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨25,13,by decide,by decide⟩ enc 274911461376 68 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨25,14,by decide,by decide⟩ enc 549789368320 134 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨25,17,by decide,by decide⟩ enc 4398080065536 4 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨25,18,by decide,by decide⟩ enc 8796126576640 120 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨25,19,by decide,by decide⟩ enc 17592219598848 128 (by decide +kernel) (by decide +kernel))]

private def rows26 : List (Cut enc) := [(Row.cut ⟨26,7,by decide,by decide⟩ enc 1108168671232 235 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨26,8,by decide,by decide⟩ enc 4415293489152 251 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨26,9,by decide,by decide⟩ enc 17626612891648 255 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨26,10,by decide,by decide⟩ enc 68786585600 4 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨26,11,by decide,by decide⟩ enc 137506062336 4 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨26,12,by decide,by decide⟩ enc 274945015808 250 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨26,13,by decide,by decide⟩ enc 549822922752 61 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨26,16,by decide,by decide⟩ enc 4398113619968 2 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨26,17,by decide,by decide⟩ enc 8796160131072 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨26,18,by decide,by decide⟩ enc 17592253153280 186 (by decide +kernel) (by decide +kernel))]

private def rows27 : List (Cut enc) := [(Row.cut ⟨27,6,by decide,by decide⟩ enc 558479966208 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨27,7,by decide,by decide⟩ enc 2216337342464 84 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨27,8,by decide,by decide⟩ enc 8830586978304 68 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨27,9,by decide,by decide⟩ enc 68853694464 169 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨27,11,by decide,by decide⟩ enc 275012124672 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨27,12,by decide,by decide⟩ enc 549890031616 4 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨27,13,by decide,by decide⟩ enc 1099645845504 240 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨27,16,by decide,by decide⟩ enc 8796227239936 2 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨27,17,by decide,by decide⟩ enc 17592320262144 67 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨27,18,by decide,by decide⟩ enc 134217728 23 (by decide +kernel) (by decide +kernel))]

private def rows28 : List (Cut enc) := [(Row.cut ⟨28,6,by decide,by decide⟩ enc 1116959932416 239 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨28,7,by decide,by decide⟩ enc 4432674684928 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨28,8,by decide,by decide⟩ enc 17661173956608 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨28,9,by decide,by decide⟩ enc 137707388928 64 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨28,11,by decide,by decide⟩ enc 550024249344 123 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨28,12,by decide,by decide⟩ enc 1099780063232 173 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨28,13,by decide,by decide⟩ enc 2199291691008 128 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨28,15,by decide,by decide⟩ enc 8796361457664 2 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨28,16,by decide,by decide⟩ enc 17592454479872 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨28,17,by decide,by decide⟩ enc 268435456 56 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨28,18,by decide,by decide⟩ enc 268435456 192 (by decide +kernel) (by decide +kernel))]

private def rows29 : List (Cut enc) := [(Row.cut ⟨29,6,by decide,by decide⟩ enc 2233919864832 235 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨29,7,by decide,by decide⟩ enc 8865349369856 251 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨29,8,by decide,by decide⟩ enc 137975824384 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨29,10,by decide,by decide⟩ enc 550292684800 6 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨29,11,by decide,by decide⟩ enc 1100048498688 64 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨29,12,by decide,by decide⟩ enc 2199560126464 125 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨29,15,by decide,by decide⟩ enc 17592722915328 6 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨29,16,by decide,by decide⟩ enc 536870912 59 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨29,17,by decide,by decide⟩ enc 536870912 134 (by decide +kernel) (by decide +kernel))]

private def rows30 : List (Cut enc) := [(Row.cut ⟨30,5,by decide,by decide⟩ enc 1134945107968 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨30,6,by decide,by decide⟩ enc 4467839729664 84 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨30,7,by decide,by decide⟩ enc 17730698739712 68 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨30,8,by decide,by decide⟩ enc 275951648768 233 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨30,10,by decide,by decide⟩ enc 1100585369600 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨30,11,by decide,by decide⟩ enc 2200096997376 151 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨30,12,by decide,by decide⟩ enc 4399120252928 224 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨30,16,by decide,by decide⟩ enc 1073741824 194 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨30,17,by decide,by decide⟩ enc 1073741824 41 (by decide +kernel) (by decide +kernel))]

private def rows31 : List (Cut enc) := [(Row.cut ⟨31,5,by decide,by decide⟩ enc 2269890215936 239 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨31,6,by decide,by decide⟩ enc 8935679459328 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨31,7,by decide,by decide⟩ enc 277025390592 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨31,8,by decide,by decide⟩ enc 551903297536 64 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨31,9,by decide,by decide⟩ enc 1101659111424 2 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨31,10,by decide,by decide⟩ enc 2201170739200 64 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨31,11,by decide,by decide⟩ enc 4400193994752 237 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨31,14,by decide,by decide⟩ enc 2147483648 6 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨31,15,by decide,by decide⟩ enc 2147483648 41 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨31,17,by decide,by decide⟩ enc 2147483648 64 (by decide +kernel) (by decide +kernel))]

private def rows32 : List (Cut enc) := [(Row.cut ⟨32,5,by decide,by decide⟩ enc 4539780431872 235 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨32,6,by decide,by decide⟩ enc 17871358918656 251 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨32,7,by decide,by decide⟩ enc 554050781184 239 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨32,8,by decide,by decide⟩ enc 1103806595072 20 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨32,9,by decide,by decide⟩ enc 2203318222848 2 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨32,10,by decide,by decide⟩ enc 4402341478400 186 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨32,11,by decide,by decide⟩ enc 8800387989504 105 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨32,12,by decide,by decide⟩ enc 17596481011712 4 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨32,14,by decide,by decide⟩ enc 4294967296 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨32,15,by decide,by decide⟩ enc 4294967296 234 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨32,16,by decide,by decide⟩ enc 4294967296 4 (by decide +kernel) (by decide +kernel))]

private def rows33 : List (Cut enc) := [(Row.cut ⟨33,4,by decide,by decide⟩ enc 2345052143616 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨33,5,by decide,by decide⟩ enc 9079560863744 84 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨33,6,by decide,by decide⟩ enc 558345748480 4 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨33,7,by decide,by decide⟩ enc 1108101562368 233 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨33,10,by decide,by decide⟩ enc 8804682956800 151 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨33,11,by decide,by decide⟩ enc 17600775979008 80 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨33,14,by decide,by decide⟩ enc 8589934592 66 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨33,16,by decide,by decide⟩ enc 8589934592 61 (by decide +kernel) (by decide +kernel))]

private def rows34 : List (Cut enc) := [(Row.cut ⟨34,4,by decide,by decide⟩ enc 4690104287232 239 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨34,5,by decide,by decide⟩ enc 18159121727488 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨34,6,by decide,by decide⟩ enc 1116691496960 175 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨34,7,by decide,by decide⟩ enc 2216203124736 80 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨34,8,by decide,by decide⟩ enc 4415226380288 2 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨34,9,by decide,by decide⟩ enc 8813272891392 59 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨34,10,by decide,by decide⟩ enc 17609365913600 233 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨34,11,by decide,by decide⟩ enc 17179869184 4 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨34,12,by decide,by decide⟩ enc 17179869184 2 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨34,13,by decide,by decide⟩ enc 17179869184 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨34,14,by decide,by decide⟩ enc 17179869184 16 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨34,15,by decide,by decide⟩ enc 17179869184 44 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨34,16,by decide,by decide⟩ enc 17179869184 192 (by decide +kernel) (by decide +kernel))]

private def rows35 : List (Cut enc) := [(Row.cut ⟨35,4,by decide,by decide⟩ enc 9380208574464 235 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨35,5,by decide,by decide⟩ enc 1133871366144 187 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨35,6,by decide,by decide⟩ enc 2233382993920 235 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨35,7,by decide,by decide⟩ enc 4432406249472 20 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨35,8,by decide,by decide⟩ enc 8830452760576 4 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨35,9,by decide,by decide⟩ enc 17626545782784 250 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨35,10,by decide,by decide⟩ enc 34359738368 16 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨35,13,by decide,by decide⟩ enc 34359738368 80 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨35,14,by decide,by decide⟩ enc 34359738368 151 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨35,15,by decide,by decide⟩ enc 34359738368 56 (by decide +kernel) (by decide +kernel))]

private def rows36 : List (Cut enc) := [(Row.cut ⟨36,3,by decide,by decide⟩ enc 5016521801728 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨36,4,by decide,by decide⟩ enc 18760417148928 84 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨36,5,by decide,by decide⟩ enc 2267742732288 68 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨36,6,by decide,by decide⟩ enc 4466765987840 64 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨36,8,by decide,by decide⟩ enc 17660905521152 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨36,9,by decide,by decide⟩ enc 68719476736 129 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨36,13,by decide,by decide⟩ enc 68719476736 130 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨36,14,by decide,by decide⟩ enc 68719476736 193 (by decide +kernel) (by decide +kernel))]

private def rows37 : List (Cut enc) := [(Row.cut ⟨37,3,by decide,by decide⟩ enc 10033043603456 239 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨37,4,by decide,by decide⟩ enc 2336462209024 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨37,5,by decide,by decide⟩ enc 4535485464576 171 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨37,6,by decide,by decide⟩ enc 8933531975680 16 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨37,8,by decide,by decide⟩ enc 137438953472 59 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨37,9,by decide,by decide⟩ enc 137438953472 64 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨37,12,by decide,by decide⟩ enc 137438953472 59 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨37,13,by decide,by decide⟩ enc 137438953472 17 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨37,14,by decide,by decide⟩ enc 137438953472 68 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨37,15,by decide,by decide⟩ enc 137438953472 128 (by decide +kernel) (by decide +kernel))]

private def rows38 : List (Cut enc) := [(Row.cut ⟨38,3,by decide,by decide⟩ enc 20066087206912 235 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨38,4,by decide,by decide⟩ enc 4672924418048 235 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨38,5,by decide,by decide⟩ enc 9070970929152 84 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨38,6,by decide,by decide⟩ enc 17867063951360 16 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨38,7,by decide,by decide⟩ enc 274877906944 6 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨38,8,by decide,by decide⟩ enc 274877906944 232 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨38,11,by decide,by decide⟩ enc 274877906944 1 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨38,12,by decide,by decide⟩ enc 274877906944 250 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨38,13,by decide,by decide⟩ enc 274877906944 68 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨38,14,by decide,by decide⟩ enc 274877906944 176 (by decide +kernel) (by decide +kernel))]

private def rows39 : List (Cut enc) := [(Row.cut ⟨39,2,by decide,by decide⟩ enc 11544872091648 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨39,3,by decide,by decide⟩ enc 4947802324992 20 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨39,4,by decide,by decide⟩ enc 9345848836096 64 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨39,5,by decide,by decide⟩ enc 18141941858304 169 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨39,7,by decide,by decide⟩ enc 549755813888 9 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨39,11,by decide,by decide⟩ enc 549755813888 120 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨39,13,by decide,by decide⟩ enc 549755813888 1 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨39,14,by decide,by decide⟩ enc 549755813888 6 (by decide +kernel) (by decide +kernel))]

private def rows40 : List (Cut enc) := [(Row.cut ⟨40,2,by decide,by decide⟩ enc 23089744183296 239 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨40,3,by decide,by decide⟩ enc 9895604649984 175 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨40,4,by decide,by decide⟩ enc 18691697672192 20 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨40,5,by decide,by decide⟩ enc 1099511627776 16 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨40,6,by decide,by decide⟩ enc 1099511627776 2 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨40,7,by decide,by decide⟩ enc 1099511627776 105 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨40,8,by decide,by decide⟩ enc 1099511627776 4 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨40,9,by decide,by decide⟩ enc 1099511627776 2 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨40,10,by decide,by decide⟩ enc 1099511627776 1 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨40,12,by decide,by decide⟩ enc 1099511627776 45 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨40,13,by decide,by decide⟩ enc 1099511627776 112 (by decide +kernel) (by decide +kernel))]

private def rows41 : List (Cut enc) := [(Row.cut ⟨41,2,by decide,by decide⟩ enc 10995116277760 171 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨41,3,by decide,by decide⟩ enc 19791209299968 235 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨41,4,by decide,by decide⟩ enc 2199023255552 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨41,5,by decide,by decide⟩ enc 2199023255552 4 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨41,6,by decide,by decide⟩ enc 2199023255552 2 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨41,7,by decide,by decide⟩ enc 2199023255552 80 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨41,10,by decide,by decide⟩ enc 2199023255552 64 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨41,11,by decide,by decide⟩ enc 2199023255552 151 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨41,12,by decide,by decide⟩ enc 2199023255552 125 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨41,13,by decide,by decide⟩ enc 2199023255552 128 (by decide +kernel) (by decide +kernel))]

private def rows42 : List (Cut enc) := [(Row.cut ⟨42,1,by decide,by decide⟩ enc 30786325577728 191 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨42,2,by decide,by decide⟩ enc 21990232555520 68 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨42,3,by decide,by decide⟩ enc 4398046511104 4 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨42,4,by decide,by decide⟩ enc 4398046511104 233 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨42,7,by decide,by decide⟩ enc 4398046511104 20 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨42,10,by decide,by decide⟩ enc 4398046511104 56 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨42,11,by decide,by decide⟩ enc 4398046511104 192 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨42,12,by decide,by decide⟩ enc 4398046511104 192 (by decide +kernel) (by decide +kernel))]

private def rows43 : List (Cut enc) := [(Row.cut ⟨43,1,by decide,by decide⟩ enc 26388279066624 175 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨43,2,by decide,by decide⟩ enc 8796093022208 171 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨43,3,by decide,by decide⟩ enc 8796093022208 175 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨43,4,by decide,by decide⟩ enc 8796093022208 64 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨43,6,by decide,by decide⟩ enc 8796093022208 16 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨43,8,by decide,by decide⟩ enc 8796093022208 4 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨43,9,by decide,by decide⟩ enc 8796093022208 3 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨43,10,by decide,by decide⟩ enc 8796093022208 151 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨43,11,by decide,by decide⟩ enc 8796093022208 41 (by decide +kernel) (by decide +kernel))]

private def rows44 : List (Cut enc) := [(Row.cut ⟨44,1,by decide,by decide⟩ enc 17592186044416 171 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨44,2,by decide,by decide⟩ enc 17592186044416 64 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨44,3,by decide,by decide⟩ enc 17592186044416 235 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨44,4,by decide,by decide⟩ enc 17592186044416 20 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨44,6,by decide,by decide⟩ enc 17592186044416 16 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨44,9,by decide,by decide⟩ enc 17592186044416 64 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨44,10,by decide,by decide⟩ enc 17592186044416 233 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨44,11,by decide,by decide⟩ enc 17592186044416 80 (by decide +kernel) (by decide +kernel)),
  (Row.cut ⟨44,12,by decide,by decide⟩ enc 17592186044416 4 (by decide +kernel) (by decide +kernel))]

def rows (j : Nat) : List (Cut enc) := if j < 45 then (if j < 22 then (if j < 11 then (if j < 5 then (if j < 2 then (if j < 1 then rows0 else rows1) else (if j < 3 then rows2 else (if j < 4 then rows3 else rows4))) else (if j < 8 then (if j < 6 then rows5 else (if j < 7 then rows6 else rows7)) else (if j < 9 then rows8 else (if j < 10 then rows9 else rows10)))) else (if j < 16 then (if j < 13 then (if j < 12 then rows11 else rows12) else (if j < 14 then rows13 else (if j < 15 then rows14 else rows15))) else (if j < 19 then (if j < 17 then rows16 else (if j < 18 then rows17 else rows18)) else (if j < 20 then rows19 else (if j < 21 then rows20 else rows21))))) else (if j < 33 then (if j < 27 then (if j < 24 then (if j < 23 then rows22 else rows23) else (if j < 25 then rows24 else (if j < 26 then rows25 else rows26))) else (if j < 30 then (if j < 28 then rows27 else (if j < 29 then rows28 else rows29)) else (if j < 31 then rows30 else (if j < 32 then rows31 else rows32)))) else (if j < 39 then (if j < 36 then (if j < 34 then rows33 else (if j < 35 then rows34 else rows35)) else (if j < 37 then rows36 else (if j < 38 then rows37 else rows38))) else (if j < 42 then (if j < 40 then rows39 else (if j < 41 then rows40 else rows41)) else (if j < 43 then rows42 else (if j < 44 then rows43 else rows44)))))) else []
theorem closed : search TwelveScore.weight enc rows 45 0 0 20 enc.domain true = false := by decide +kernel
theorem original {s : Nat → Bool} (free : Free s 90) (member : mask s 45 45 ∈ words) : count s 0 90 ≤ 40 := by
  have rep := Encoding.represents (enc.of_verified words 0 verified member)
  have left := search_upper free TwelveScore.weight TwelveScore.valid enc rows rep 20 closed
  have card := of_decide_eq_true (List.all_eq_true.mp population _ member)
  rw [← right_population s] at card
  have both : count s 0 90 = count s 0 45 + count s 45 45 := count_append s 0 45 45
  omega

end Erdos142Interval90.CrossingMatrix.FirstEight21
