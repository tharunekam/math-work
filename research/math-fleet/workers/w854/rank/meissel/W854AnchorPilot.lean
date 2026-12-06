import W854MeisselBridge

/-!
# The exact absolute prime rank at the boundary after the largest W854 gap

@tharunekam specializes the verified Meissel and wheel algorithms from upstream #125387.
The 22 individual semiprime blocks below cover all integers from 0 through 16252.
-/

namespace W854.MeisselAnchor

open CompactRank10425Wheel

private abbrev table := WheelTableA10425.fast
private abbrev test := WheelTableA10425.prime

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
private theorem rough_value : roughFor table 264129227 641 = 22963784 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem s0 : semiprimePart table test 264129227 641 0 768 = 607928 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem s768 : semiprimePart table test 264129227 641 768 768 = 2244642 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem s1536 : semiprimePart table test 264129227 641 1536 768 = 1270506 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem s2304 : semiprimePart table test 264129227 641 2304 768 = 884811 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem s3072 : semiprimePart table test 264129227 641 3072 768 = 655304 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem s3840 : semiprimePart table test 264129227 641 3840 768 = 521322 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem s4608 : semiprimePart table test 264129227 641 4608 768 = 404469 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem s5376 : semiprimePart table test 264129227 641 5376 768 = 373187 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem s6144 : semiprimePart table test 264129227 641 6144 768 = 299499 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem s6912 : semiprimePart table test 264129227 641 6912 768 = 244808 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem s7680 : semiprimePart table test 264129227 641 7680 768 = 209965 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem s8448 : semiprimePart table test 264129227 641 8448 768 = 181774 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem s9216 : semiprimePart table test 264129227 641 9216 768 = 158714 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem s9984 : semiprimePart table test 264129227 641 9984 768 = 124673 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem s10752 : semiprimePart table test 264129227 641 10752 768 = 101867 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem s11520 : semiprimePart table test 264129227 641 11520 768 = 84214 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem s12288 : semiprimePart table test 264129227 641 12288 768 = 71785 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem s13056 : semiprimePart table test 264129227 641 13056 768 = 49213 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem s13824 : semiprimePart table test 264129227 641 13824 768 = 34421 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem s14592 : semiprimePart table test 264129227 641 14592 768 = 23308 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem s15360 : semiprimePart table test 264129227 641 15360 768 = 8543 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem s16128 : semiprimePart table test 264129227 641 16128 125 = 116 := by decide +kernel

private theorem j0_1536 : semiprimePart table test 264129227 641 0 1536 = 2852570 :=
  joinSemiprimeParts table test 264129227 641 0 768 768 607928 2244642 s0 s768

private theorem j2304_3840 : semiprimePart table test 264129227 641 2304 1536 = 1540115 :=
  joinSemiprimeParts table test 264129227 641 2304 768 768 884811 655304 s2304 s3072

private theorem j1536_3840 : semiprimePart table test 264129227 641 1536 2304 = 2810621 :=
  joinSemiprimeParts table test 264129227 641 1536 768 1536 1270506 1540115 s1536 j2304_3840

private theorem j0_3840 : semiprimePart table test 264129227 641 0 3840 = 5663191 :=
  joinSemiprimeParts table test 264129227 641 0 1536 2304 2852570 2810621 j0_1536 j1536_3840

private theorem j4608_6144 : semiprimePart table test 264129227 641 4608 1536 = 777656 :=
  joinSemiprimeParts table test 264129227 641 4608 768 768 404469 373187 s4608 s5376

private theorem j3840_6144 : semiprimePart table test 264129227 641 3840 2304 = 1298978 :=
  joinSemiprimeParts table test 264129227 641 3840 768 1536 521322 777656 s3840 j4608_6144

private theorem j6912_8448 : semiprimePart table test 264129227 641 6912 1536 = 454773 :=
  joinSemiprimeParts table test 264129227 641 6912 768 768 244808 209965 s6912 s7680

private theorem j6144_8448 : semiprimePart table test 264129227 641 6144 2304 = 754272 :=
  joinSemiprimeParts table test 264129227 641 6144 768 1536 299499 454773 s6144 j6912_8448

private theorem j3840_8448 : semiprimePart table test 264129227 641 3840 4608 = 2053250 :=
  joinSemiprimeParts table test 264129227 641 3840 2304 2304 1298978 754272 j3840_6144 j6144_8448

private theorem j0_8448 : semiprimePart table test 264129227 641 0 8448 = 7716441 :=
  joinSemiprimeParts table test 264129227 641 0 3840 4608 5663191 2053250 j0_3840 j3840_8448

private theorem j8448_9984 : semiprimePart table test 264129227 641 8448 1536 = 340488 :=
  joinSemiprimeParts table test 264129227 641 8448 768 768 181774 158714 s8448 s9216

private theorem j10752_12288 : semiprimePart table test 264129227 641 10752 1536 = 186081 :=
  joinSemiprimeParts table test 264129227 641 10752 768 768 101867 84214 s10752 s11520

private theorem j9984_12288 : semiprimePart table test 264129227 641 9984 2304 = 310754 :=
  joinSemiprimeParts table test 264129227 641 9984 768 1536 124673 186081 s9984 j10752_12288

private theorem j8448_12288 : semiprimePart table test 264129227 641 8448 3840 = 651242 :=
  joinSemiprimeParts table test 264129227 641 8448 1536 2304 340488 310754 j8448_9984 j9984_12288

private theorem j13056_14592 : semiprimePart table test 264129227 641 13056 1536 = 83634 :=
  joinSemiprimeParts table test 264129227 641 13056 768 768 49213 34421 s13056 s13824

private theorem j12288_14592 : semiprimePart table test 264129227 641 12288 2304 = 155419 :=
  joinSemiprimeParts table test 264129227 641 12288 768 1536 71785 83634 s12288 j13056_14592

private theorem j15360_16253 : semiprimePart table test 264129227 641 15360 893 = 8659 :=
  joinSemiprimeParts table test 264129227 641 15360 768 125 8543 116 s15360 s16128

private theorem j14592_16253 : semiprimePart table test 264129227 641 14592 1661 = 31967 :=
  joinSemiprimeParts table test 264129227 641 14592 768 893 23308 8659 s14592 j15360_16253

private theorem j12288_16253 : semiprimePart table test 264129227 641 12288 3965 = 187386 :=
  joinSemiprimeParts table test 264129227 641 12288 2304 1661 155419 31967 j12288_14592 j14592_16253

private theorem j8448_16253 : semiprimePart table test 264129227 641 8448 7805 = 838628 :=
  joinSemiprimeParts table test 264129227 641 8448 3840 3965 651242 187386 j8448_12288 j12288_16253

private theorem j0_16253 : semiprimePart table test 264129227 641 0 16253 = 8555069 :=
  joinSemiprimeParts table test 264129227 641 0 8448 7805 7716441 838628 j0_8448 j8448_16253

theorem count_264129227 : Nat.primeCounting 264129227 = 14408830 :=
  rank_of_computed (x := 264129227) (y := 641) (z := 16252)
    (rough := 22963784) (pairs := 8555069) table test
    WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    rough_value j0_16253 (by decide +kernel)

#print axioms count_264129227

end W854.MeisselAnchor
