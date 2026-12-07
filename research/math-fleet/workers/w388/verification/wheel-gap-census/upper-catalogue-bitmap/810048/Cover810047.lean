prelude
import OldInterval
import PrimeProgressions
import ArmLeft1
import ArmRight769918
import ArmRight771966
import ArmRight774014
import ArmRight776062
import ArmRight778110
import ArmRight780158
import ArmRight782206
import ArmRight784254
import ArmRight786302
import ArmRight788350
import ArmRight790398
import ArmRight792446
import ArmRight794494
import ArmRight795518
import ArmRight796542
import ArmRight797054
import ArmRight797566
import ArmRight798078
import ArmRight798590
import ArmRight799102
import ArmRight799614
import ArmRight800126
import ArmRight800638
import ArmRight801150
import ArmRight801662
import ArmRight802174
import ArmRight802686
import ArmRight803198
import ArmRight803710
import ArmRight804222
import ArmRight804734
import ArmRight805246
import ArmRight805758
import ArmRight806270
import ArmRight806782
import ArmRight807294
import ArmRight807806
import ArmRight808318
import ArmRight808830
import ArmRight809342
import ArmRight809854
namespace W388Extension
open W388CoverCertificate W388PrimeProgressions
private theorem node0 : ∀ d, 1 ≤ d → d < 769918 → HasSmallDivisor anchor 128257 d := by
  intro d lo hi
  exact (Nat.lt_or_ge d 367).elim (fun h => ArmLeft1.covers d lo h) (fun h => old_interval d h hi)

private theorem node1 : ∀ d, 769918 ≤ d → d < 774014 → HasSmallDivisor anchor 128257 d := by
  intro d lo hi
  exact (Nat.lt_or_ge d 771966).elim (fun h => ArmRight769918.covers d lo h) (fun h => ArmRight771966.covers d h hi)

private theorem node2 : ∀ d, 774014 ≤ d → d < 778110 → HasSmallDivisor anchor 128257 d := by
  intro d lo hi
  exact (Nat.lt_or_ge d 776062).elim (fun h => ArmRight774014.covers d lo h) (fun h => ArmRight776062.covers d h hi)

private theorem node3 : ∀ d, 778110 ≤ d → d < 782206 → HasSmallDivisor anchor 128257 d := by
  intro d lo hi
  exact (Nat.lt_or_ge d 780158).elim (fun h => ArmRight778110.covers d lo h) (fun h => ArmRight780158.covers d h hi)

private theorem node4 : ∀ d, 782206 ≤ d → d < 786302 → HasSmallDivisor anchor 128257 d := by
  intro d lo hi
  exact (Nat.lt_or_ge d 784254).elim (fun h => ArmRight782206.covers d lo h) (fun h => ArmRight784254.covers d h hi)

private theorem node5 : ∀ d, 786302 ≤ d → d < 790398 → HasSmallDivisor anchor 128257 d := by
  intro d lo hi
  exact (Nat.lt_or_ge d 788350).elim (fun h => ArmRight786302.covers d lo h) (fun h => ArmRight788350.covers d h hi)

private theorem node6 : ∀ d, 790398 ≤ d → d < 794494 → HasSmallDivisor anchor 128257 d := by
  intro d lo hi
  exact (Nat.lt_or_ge d 792446).elim (fun h => ArmRight790398.covers d lo h) (fun h => ArmRight792446.covers d h hi)

private theorem node7 : ∀ d, 794494 ≤ d → d < 796542 → HasSmallDivisor anchor 128257 d := by
  intro d lo hi
  exact (Nat.lt_or_ge d 795518).elim (fun h => ArmRight794494.covers d lo h) (fun h => ArmRight795518.covers d h hi)

private theorem node8 : ∀ d, 796542 ≤ d → d < 797566 → HasSmallDivisor anchor 128257 d := by
  intro d lo hi
  exact (Nat.lt_or_ge d 797054).elim (fun h => ArmRight796542.covers d lo h) (fun h => ArmRight797054.covers d h hi)

private theorem node9 : ∀ d, 797566 ≤ d → d < 798590 → HasSmallDivisor anchor 128257 d := by
  intro d lo hi
  exact (Nat.lt_or_ge d 798078).elim (fun h => ArmRight797566.covers d lo h) (fun h => ArmRight798078.covers d h hi)

private theorem node10 : ∀ d, 798590 ≤ d → d < 799614 → HasSmallDivisor anchor 128257 d := by
  intro d lo hi
  exact (Nat.lt_or_ge d 799102).elim (fun h => ArmRight798590.covers d lo h) (fun h => ArmRight799102.covers d h hi)

private theorem node11 : ∀ d, 799614 ≤ d → d < 800638 → HasSmallDivisor anchor 128257 d := by
  intro d lo hi
  exact (Nat.lt_or_ge d 800126).elim (fun h => ArmRight799614.covers d lo h) (fun h => ArmRight800126.covers d h hi)

private theorem node12 : ∀ d, 800638 ≤ d → d < 801662 → HasSmallDivisor anchor 128257 d := by
  intro d lo hi
  exact (Nat.lt_or_ge d 801150).elim (fun h => ArmRight800638.covers d lo h) (fun h => ArmRight801150.covers d h hi)

private theorem node13 : ∀ d, 801662 ≤ d → d < 802686 → HasSmallDivisor anchor 128257 d := by
  intro d lo hi
  exact (Nat.lt_or_ge d 802174).elim (fun h => ArmRight801662.covers d lo h) (fun h => ArmRight802174.covers d h hi)

private theorem node14 : ∀ d, 802686 ≤ d → d < 803710 → HasSmallDivisor anchor 128257 d := by
  intro d lo hi
  exact (Nat.lt_or_ge d 803198).elim (fun h => ArmRight802686.covers d lo h) (fun h => ArmRight803198.covers d h hi)

private theorem node15 : ∀ d, 803710 ≤ d → d < 804734 → HasSmallDivisor anchor 128257 d := by
  intro d lo hi
  exact (Nat.lt_or_ge d 804222).elim (fun h => ArmRight803710.covers d lo h) (fun h => ArmRight804222.covers d h hi)

private theorem node16 : ∀ d, 804734 ≤ d → d < 805758 → HasSmallDivisor anchor 128257 d := by
  intro d lo hi
  exact (Nat.lt_or_ge d 805246).elim (fun h => ArmRight804734.covers d lo h) (fun h => ArmRight805246.covers d h hi)

private theorem node17 : ∀ d, 805758 ≤ d → d < 806782 → HasSmallDivisor anchor 128257 d := by
  intro d lo hi
  exact (Nat.lt_or_ge d 806270).elim (fun h => ArmRight805758.covers d lo h) (fun h => ArmRight806270.covers d h hi)

private theorem node18 : ∀ d, 806782 ≤ d → d < 807806 → HasSmallDivisor anchor 128257 d := by
  intro d lo hi
  exact (Nat.lt_or_ge d 807294).elim (fun h => ArmRight806782.covers d lo h) (fun h => ArmRight807294.covers d h hi)

private theorem node19 : ∀ d, 807806 ≤ d → d < 808830 → HasSmallDivisor anchor 128257 d := by
  intro d lo hi
  exact (Nat.lt_or_ge d 808318).elim (fun h => ArmRight807806.covers d lo h) (fun h => ArmRight808318.covers d h hi)

private theorem node20 : ∀ d, 808830 ≤ d → d < 809854 → HasSmallDivisor anchor 128257 d := by
  intro d lo hi
  exact (Nat.lt_or_ge d 809342).elim (fun h => ArmRight808830.covers d lo h) (fun h => ArmRight809342.covers d h hi)

private theorem node21 : ∀ d, 1 ≤ d → d < 774014 → HasSmallDivisor anchor 128257 d := by
  intro d lo hi
  exact (Nat.lt_or_ge d 769918).elim (fun h => node0 d lo h) (fun h => node1 d h hi)

private theorem node22 : ∀ d, 774014 ≤ d → d < 782206 → HasSmallDivisor anchor 128257 d := by
  intro d lo hi
  exact (Nat.lt_or_ge d 778110).elim (fun h => node2 d lo h) (fun h => node3 d h hi)

private theorem node23 : ∀ d, 782206 ≤ d → d < 790398 → HasSmallDivisor anchor 128257 d := by
  intro d lo hi
  exact (Nat.lt_or_ge d 786302).elim (fun h => node4 d lo h) (fun h => node5 d h hi)

private theorem node24 : ∀ d, 790398 ≤ d → d < 796542 → HasSmallDivisor anchor 128257 d := by
  intro d lo hi
  exact (Nat.lt_or_ge d 794494).elim (fun h => node6 d lo h) (fun h => node7 d h hi)

private theorem node25 : ∀ d, 796542 ≤ d → d < 798590 → HasSmallDivisor anchor 128257 d := by
  intro d lo hi
  exact (Nat.lt_or_ge d 797566).elim (fun h => node8 d lo h) (fun h => node9 d h hi)

private theorem node26 : ∀ d, 798590 ≤ d → d < 800638 → HasSmallDivisor anchor 128257 d := by
  intro d lo hi
  exact (Nat.lt_or_ge d 799614).elim (fun h => node10 d lo h) (fun h => node11 d h hi)

private theorem node27 : ∀ d, 800638 ≤ d → d < 802686 → HasSmallDivisor anchor 128257 d := by
  intro d lo hi
  exact (Nat.lt_or_ge d 801662).elim (fun h => node12 d lo h) (fun h => node13 d h hi)

private theorem node28 : ∀ d, 802686 ≤ d → d < 804734 → HasSmallDivisor anchor 128257 d := by
  intro d lo hi
  exact (Nat.lt_or_ge d 803710).elim (fun h => node14 d lo h) (fun h => node15 d h hi)

private theorem node29 : ∀ d, 804734 ≤ d → d < 806782 → HasSmallDivisor anchor 128257 d := by
  intro d lo hi
  exact (Nat.lt_or_ge d 805758).elim (fun h => node16 d lo h) (fun h => node17 d h hi)

private theorem node30 : ∀ d, 806782 ≤ d → d < 808830 → HasSmallDivisor anchor 128257 d := by
  intro d lo hi
  exact (Nat.lt_or_ge d 807806).elim (fun h => node18 d lo h) (fun h => node19 d h hi)

private theorem node31 : ∀ d, 808830 ≤ d → d < 810048 → HasSmallDivisor anchor 128257 d := by
  intro d lo hi
  exact (Nat.lt_or_ge d 809854).elim (fun h => node20 d lo h) (fun h => ArmRight809854.covers d h hi)

private theorem node32 : ∀ d, 1 ≤ d → d < 782206 → HasSmallDivisor anchor 128257 d := by
  intro d lo hi
  exact (Nat.lt_or_ge d 774014).elim (fun h => node21 d lo h) (fun h => node22 d h hi)

private theorem node33 : ∀ d, 782206 ≤ d → d < 796542 → HasSmallDivisor anchor 128257 d := by
  intro d lo hi
  exact (Nat.lt_or_ge d 790398).elim (fun h => node23 d lo h) (fun h => node24 d h hi)

private theorem node34 : ∀ d, 796542 ≤ d → d < 800638 → HasSmallDivisor anchor 128257 d := by
  intro d lo hi
  exact (Nat.lt_or_ge d 798590).elim (fun h => node25 d lo h) (fun h => node26 d h hi)

private theorem node35 : ∀ d, 800638 ≤ d → d < 804734 → HasSmallDivisor anchor 128257 d := by
  intro d lo hi
  exact (Nat.lt_or_ge d 802686).elim (fun h => node27 d lo h) (fun h => node28 d h hi)

private theorem node36 : ∀ d, 804734 ≤ d → d < 808830 → HasSmallDivisor anchor 128257 d := by
  intro d lo hi
  exact (Nat.lt_or_ge d 806782).elim (fun h => node29 d lo h) (fun h => node30 d h hi)

private theorem node37 : ∀ d, 1 ≤ d → d < 796542 → HasSmallDivisor anchor 128257 d := by
  intro d lo hi
  exact (Nat.lt_or_ge d 782206).elim (fun h => node32 d lo h) (fun h => node33 d h hi)

private theorem node38 : ∀ d, 796542 ≤ d → d < 804734 → HasSmallDivisor anchor 128257 d := by
  intro d lo hi
  exact (Nat.lt_or_ge d 800638).elim (fun h => node34 d lo h) (fun h => node35 d h hi)

private theorem node39 : ∀ d, 804734 ≤ d → d < 810048 → HasSmallDivisor anchor 128257 d := by
  intro d lo hi
  exact (Nat.lt_or_ge d 808830).elim (fun h => node36 d lo h) (fun h => node31 d h hi)

private theorem node40 : ∀ d, 1 ≤ d → d < 804734 → HasSmallDivisor anchor 128257 d := by
  intro d lo hi
  exact (Nat.lt_or_ge d 796542).elim (fun h => node37 d lo h) (fun h => node38 d h hi)

private theorem node41 : ∀ d, 1 ≤ d → d < 810048 → HasSmallDivisor anchor 128257 d := by
  intro d lo hi
  exact (Nat.lt_or_ge d 804734).elim (fun h => node40 d lo h) (fun h => node39 d h hi)

theorem small_divisors : ∀ n, 1 ≤ n → n ≤ 810047 → HasSmallDivisor anchor 128257 n := by
  intro n lo hi
  exact node41 n lo (by omega)
theorem prime_class_cover : ∃ b : Nat → Nat, ∀ n, 1 ≤ n → n ≤ 810047 → ∃ p, p≤128257 ∧ PrimeByDivisors p ∧ n%p=b p%p := cover_of_small_divisors small_divisors
#print axioms small_divisors
#print axioms prime_class_cover
end W388Extension
