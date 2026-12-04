import ProjectionCertificate

namespace PerkelCertificate

noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

private theorem joinRanges {P : Nat → Prop} {s m n : Nat}
    (left : ∀ i ∈ List.range' s m, P i)
    (right : ∀ i ∈ List.range' (s + m) n, P i) :
    ∀ i ∈ List.range' s (m + n), P i := by
  intro i hi
  rw [← List.range'_append_1 (s := s) (m := m) (n := n), List.mem_append] at hi
  exact hi.elim (left i) (right i)

private theorem cacheBlock_0_24 :
    ∀ i ∈ List.range' 0 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_24_24 :
    ∀ i ∈ List.range' 24 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_48_24 :
    ∀ i ∈ List.range' 48 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_72_24 :
    ∀ i ∈ List.range' 72 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_96_24 :
    ∀ i ∈ List.range' 96 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_120_24 :
    ∀ i ∈ List.range' 120 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_144_24 :
    ∀ i ∈ List.range' 144 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_168_24 :
    ∀ i ∈ List.range' 168 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_192_24 :
    ∀ i ∈ List.range' 192 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_216_24 :
    ∀ i ∈ List.range' 216 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_240_24 :
    ∀ i ∈ List.range' 240 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_264_24 :
    ∀ i ∈ List.range' 264 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_288_24 :
    ∀ i ∈ List.range' 288 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_312_24 :
    ∀ i ∈ List.range' 312 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_336_24 :
    ∀ i ∈ List.range' 336 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_360_24 :
    ∀ i ∈ List.range' 360 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_384_24 :
    ∀ i ∈ List.range' 384 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_408_24 :
    ∀ i ∈ List.range' 408 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_432_24 :
    ∀ i ∈ List.range' 432 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_456_24 :
    ∀ i ∈ List.range' 456 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_480_24 :
    ∀ i ∈ List.range' 480 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_504_24 :
    ∀ i ∈ List.range' 504 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_528_24 :
    ∀ i ∈ List.range' 528 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_552_24 :
    ∀ i ∈ List.range' 552 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_576_24 :
    ∀ i ∈ List.range' 576 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_600_24 :
    ∀ i ∈ List.range' 600 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_624_24 :
    ∀ i ∈ List.range' 624 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_648_24 :
    ∀ i ∈ List.range' 648 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_672_24 :
    ∀ i ∈ List.range' 672 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_696_24 :
    ∀ i ∈ List.range' 696 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_720_24 :
    ∀ i ∈ List.range' 720 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_744_24 :
    ∀ i ∈ List.range' 744 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_768_24 :
    ∀ i ∈ List.range' 768 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_792_24 :
    ∀ i ∈ List.range' 792 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_816_24 :
    ∀ i ∈ List.range' 816 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_840_24 :
    ∀ i ∈ List.range' 840 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_864_24 :
    ∀ i ∈ List.range' 864 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_888_24 :
    ∀ i ∈ List.range' 888 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_912_24 :
    ∀ i ∈ List.range' 912 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_936_24 :
    ∀ i ∈ List.range' 936 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_960_24 :
    ∀ i ∈ List.range' 960 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_984_24 :
    ∀ i ∈ List.range' 984 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_1008_24 :
    ∀ i ∈ List.range' 1008 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_1032_24 :
    ∀ i ∈ List.range' 1032 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_1056_24 :
    ∀ i ∈ List.range' 1056 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_1080_24 :
    ∀ i ∈ List.range' 1080 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_1104_24 :
    ∀ i ∈ List.range' 1104 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_1128_24 :
    ∀ i ∈ List.range' 1128 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_1152_24 :
    ∀ i ∈ List.range' 1152 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_1176_24 :
    ∀ i ∈ List.range' 1176 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_1200_24 :
    ∀ i ∈ List.range' 1200 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_1224_24 :
    ∀ i ∈ List.range' 1224 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_1248_24 :
    ∀ i ∈ List.range' 1248 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_1272_24 :
    ∀ i ∈ List.range' 1272 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_1296_24 :
    ∀ i ∈ List.range' 1296 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_1320_24 :
    ∀ i ∈ List.range' 1320 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_1344_24 :
    ∀ i ∈ List.range' 1344 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_1368_24 :
    ∀ i ∈ List.range' 1368 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_1392_24 :
    ∀ i ∈ List.range' 1392 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_1416_24 :
    ∀ i ∈ List.range' 1416 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_1440_24 :
    ∀ i ∈ List.range' 1440 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_1464_24 :
    ∀ i ∈ List.range' 1464 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_1488_24 :
    ∀ i ∈ List.range' 1488 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_1512_24 :
    ∀ i ∈ List.range' 1512 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_1536_24 :
    ∀ i ∈ List.range' 1536 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_1560_24 :
    ∀ i ∈ List.range' 1560 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_1584_24 :
    ∀ i ∈ List.range' 1584 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_1608_24 :
    ∀ i ∈ List.range' 1608 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_1632_24 :
    ∀ i ∈ List.range' 1632 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_1656_24 :
    ∀ i ∈ List.range' 1656 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_1680_24 :
    ∀ i ∈ List.range' 1680 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_1704_24 :
    ∀ i ∈ List.range' 1704 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_1728_24 :
    ∀ i ∈ List.range' 1728 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_1752_24 :
    ∀ i ∈ List.range' 1752 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_1776_24 :
    ∀ i ∈ List.range' 1776 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_1800_24 :
    ∀ i ∈ List.range' 1800 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_1824_24 :
    ∀ i ∈ List.range' 1824 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_1848_24 :
    ∀ i ∈ List.range' 1848 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_1872_24 :
    ∀ i ∈ List.range' 1872 24, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_1896_13 :
    ∀ i ∈ List.range' 1896 13, RangeValid (Data.rangeAt i) := by decide +kernel

private theorem cacheBlock_0_48 :
    ∀ i ∈ List.range' 0 48, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 0) (m := 24) (n := 24) cacheBlock_0_24 cacheBlock_24_24

private theorem cacheBlock_48_48 :
    ∀ i ∈ List.range' 48 48, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 48) (m := 24) (n := 24) cacheBlock_48_24 cacheBlock_72_24

private theorem cacheBlock_96_48 :
    ∀ i ∈ List.range' 96 48, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 96) (m := 24) (n := 24) cacheBlock_96_24 cacheBlock_120_24

private theorem cacheBlock_144_48 :
    ∀ i ∈ List.range' 144 48, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 144) (m := 24) (n := 24) cacheBlock_144_24 cacheBlock_168_24

private theorem cacheBlock_192_48 :
    ∀ i ∈ List.range' 192 48, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 192) (m := 24) (n := 24) cacheBlock_192_24 cacheBlock_216_24

private theorem cacheBlock_240_48 :
    ∀ i ∈ List.range' 240 48, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 240) (m := 24) (n := 24) cacheBlock_240_24 cacheBlock_264_24

private theorem cacheBlock_288_48 :
    ∀ i ∈ List.range' 288 48, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 288) (m := 24) (n := 24) cacheBlock_288_24 cacheBlock_312_24

private theorem cacheBlock_336_48 :
    ∀ i ∈ List.range' 336 48, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 336) (m := 24) (n := 24) cacheBlock_336_24 cacheBlock_360_24

private theorem cacheBlock_384_48 :
    ∀ i ∈ List.range' 384 48, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 384) (m := 24) (n := 24) cacheBlock_384_24 cacheBlock_408_24

private theorem cacheBlock_432_48 :
    ∀ i ∈ List.range' 432 48, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 432) (m := 24) (n := 24) cacheBlock_432_24 cacheBlock_456_24

private theorem cacheBlock_480_48 :
    ∀ i ∈ List.range' 480 48, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 480) (m := 24) (n := 24) cacheBlock_480_24 cacheBlock_504_24

private theorem cacheBlock_528_48 :
    ∀ i ∈ List.range' 528 48, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 528) (m := 24) (n := 24) cacheBlock_528_24 cacheBlock_552_24

private theorem cacheBlock_576_48 :
    ∀ i ∈ List.range' 576 48, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 576) (m := 24) (n := 24) cacheBlock_576_24 cacheBlock_600_24

private theorem cacheBlock_624_48 :
    ∀ i ∈ List.range' 624 48, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 624) (m := 24) (n := 24) cacheBlock_624_24 cacheBlock_648_24

private theorem cacheBlock_672_48 :
    ∀ i ∈ List.range' 672 48, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 672) (m := 24) (n := 24) cacheBlock_672_24 cacheBlock_696_24

private theorem cacheBlock_720_48 :
    ∀ i ∈ List.range' 720 48, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 720) (m := 24) (n := 24) cacheBlock_720_24 cacheBlock_744_24

private theorem cacheBlock_768_48 :
    ∀ i ∈ List.range' 768 48, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 768) (m := 24) (n := 24) cacheBlock_768_24 cacheBlock_792_24

private theorem cacheBlock_816_48 :
    ∀ i ∈ List.range' 816 48, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 816) (m := 24) (n := 24) cacheBlock_816_24 cacheBlock_840_24

private theorem cacheBlock_864_48 :
    ∀ i ∈ List.range' 864 48, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 864) (m := 24) (n := 24) cacheBlock_864_24 cacheBlock_888_24

private theorem cacheBlock_912_48 :
    ∀ i ∈ List.range' 912 48, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 912) (m := 24) (n := 24) cacheBlock_912_24 cacheBlock_936_24

private theorem cacheBlock_960_48 :
    ∀ i ∈ List.range' 960 48, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 960) (m := 24) (n := 24) cacheBlock_960_24 cacheBlock_984_24

private theorem cacheBlock_1008_48 :
    ∀ i ∈ List.range' 1008 48, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 1008) (m := 24) (n := 24) cacheBlock_1008_24 cacheBlock_1032_24

private theorem cacheBlock_1056_48 :
    ∀ i ∈ List.range' 1056 48, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 1056) (m := 24) (n := 24) cacheBlock_1056_24 cacheBlock_1080_24

private theorem cacheBlock_1104_48 :
    ∀ i ∈ List.range' 1104 48, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 1104) (m := 24) (n := 24) cacheBlock_1104_24 cacheBlock_1128_24

private theorem cacheBlock_1152_48 :
    ∀ i ∈ List.range' 1152 48, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 1152) (m := 24) (n := 24) cacheBlock_1152_24 cacheBlock_1176_24

private theorem cacheBlock_1200_48 :
    ∀ i ∈ List.range' 1200 48, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 1200) (m := 24) (n := 24) cacheBlock_1200_24 cacheBlock_1224_24

private theorem cacheBlock_1248_48 :
    ∀ i ∈ List.range' 1248 48, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 1248) (m := 24) (n := 24) cacheBlock_1248_24 cacheBlock_1272_24

private theorem cacheBlock_1296_48 :
    ∀ i ∈ List.range' 1296 48, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 1296) (m := 24) (n := 24) cacheBlock_1296_24 cacheBlock_1320_24

private theorem cacheBlock_1344_48 :
    ∀ i ∈ List.range' 1344 48, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 1344) (m := 24) (n := 24) cacheBlock_1344_24 cacheBlock_1368_24

private theorem cacheBlock_1392_48 :
    ∀ i ∈ List.range' 1392 48, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 1392) (m := 24) (n := 24) cacheBlock_1392_24 cacheBlock_1416_24

private theorem cacheBlock_1440_48 :
    ∀ i ∈ List.range' 1440 48, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 1440) (m := 24) (n := 24) cacheBlock_1440_24 cacheBlock_1464_24

private theorem cacheBlock_1488_48 :
    ∀ i ∈ List.range' 1488 48, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 1488) (m := 24) (n := 24) cacheBlock_1488_24 cacheBlock_1512_24

private theorem cacheBlock_1536_48 :
    ∀ i ∈ List.range' 1536 48, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 1536) (m := 24) (n := 24) cacheBlock_1536_24 cacheBlock_1560_24

private theorem cacheBlock_1584_48 :
    ∀ i ∈ List.range' 1584 48, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 1584) (m := 24) (n := 24) cacheBlock_1584_24 cacheBlock_1608_24

private theorem cacheBlock_1632_48 :
    ∀ i ∈ List.range' 1632 48, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 1632) (m := 24) (n := 24) cacheBlock_1632_24 cacheBlock_1656_24

private theorem cacheBlock_1680_48 :
    ∀ i ∈ List.range' 1680 48, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 1680) (m := 24) (n := 24) cacheBlock_1680_24 cacheBlock_1704_24

private theorem cacheBlock_1728_48 :
    ∀ i ∈ List.range' 1728 48, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 1728) (m := 24) (n := 24) cacheBlock_1728_24 cacheBlock_1752_24

private theorem cacheBlock_1776_48 :
    ∀ i ∈ List.range' 1776 48, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 1776) (m := 24) (n := 24) cacheBlock_1776_24 cacheBlock_1800_24

private theorem cacheBlock_1824_48 :
    ∀ i ∈ List.range' 1824 48, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 1824) (m := 24) (n := 24) cacheBlock_1824_24 cacheBlock_1848_24

private theorem cacheBlock_1872_37 :
    ∀ i ∈ List.range' 1872 37, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 1872) (m := 24) (n := 13) cacheBlock_1872_24 cacheBlock_1896_13

private theorem cacheBlock_0_96 :
    ∀ i ∈ List.range' 0 96, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 0) (m := 48) (n := 48) cacheBlock_0_48 cacheBlock_48_48

private theorem cacheBlock_96_96 :
    ∀ i ∈ List.range' 96 96, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 96) (m := 48) (n := 48) cacheBlock_96_48 cacheBlock_144_48

private theorem cacheBlock_192_96 :
    ∀ i ∈ List.range' 192 96, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 192) (m := 48) (n := 48) cacheBlock_192_48 cacheBlock_240_48

private theorem cacheBlock_288_96 :
    ∀ i ∈ List.range' 288 96, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 288) (m := 48) (n := 48) cacheBlock_288_48 cacheBlock_336_48

private theorem cacheBlock_384_96 :
    ∀ i ∈ List.range' 384 96, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 384) (m := 48) (n := 48) cacheBlock_384_48 cacheBlock_432_48

private theorem cacheBlock_480_96 :
    ∀ i ∈ List.range' 480 96, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 480) (m := 48) (n := 48) cacheBlock_480_48 cacheBlock_528_48

private theorem cacheBlock_576_96 :
    ∀ i ∈ List.range' 576 96, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 576) (m := 48) (n := 48) cacheBlock_576_48 cacheBlock_624_48

private theorem cacheBlock_672_96 :
    ∀ i ∈ List.range' 672 96, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 672) (m := 48) (n := 48) cacheBlock_672_48 cacheBlock_720_48

private theorem cacheBlock_768_96 :
    ∀ i ∈ List.range' 768 96, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 768) (m := 48) (n := 48) cacheBlock_768_48 cacheBlock_816_48

private theorem cacheBlock_864_96 :
    ∀ i ∈ List.range' 864 96, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 864) (m := 48) (n := 48) cacheBlock_864_48 cacheBlock_912_48

private theorem cacheBlock_960_96 :
    ∀ i ∈ List.range' 960 96, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 960) (m := 48) (n := 48) cacheBlock_960_48 cacheBlock_1008_48

private theorem cacheBlock_1056_96 :
    ∀ i ∈ List.range' 1056 96, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 1056) (m := 48) (n := 48) cacheBlock_1056_48 cacheBlock_1104_48

private theorem cacheBlock_1152_96 :
    ∀ i ∈ List.range' 1152 96, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 1152) (m := 48) (n := 48) cacheBlock_1152_48 cacheBlock_1200_48

private theorem cacheBlock_1248_96 :
    ∀ i ∈ List.range' 1248 96, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 1248) (m := 48) (n := 48) cacheBlock_1248_48 cacheBlock_1296_48

private theorem cacheBlock_1344_96 :
    ∀ i ∈ List.range' 1344 96, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 1344) (m := 48) (n := 48) cacheBlock_1344_48 cacheBlock_1392_48

private theorem cacheBlock_1440_96 :
    ∀ i ∈ List.range' 1440 96, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 1440) (m := 48) (n := 48) cacheBlock_1440_48 cacheBlock_1488_48

private theorem cacheBlock_1536_96 :
    ∀ i ∈ List.range' 1536 96, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 1536) (m := 48) (n := 48) cacheBlock_1536_48 cacheBlock_1584_48

private theorem cacheBlock_1632_96 :
    ∀ i ∈ List.range' 1632 96, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 1632) (m := 48) (n := 48) cacheBlock_1632_48 cacheBlock_1680_48

private theorem cacheBlock_1728_96 :
    ∀ i ∈ List.range' 1728 96, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 1728) (m := 48) (n := 48) cacheBlock_1728_48 cacheBlock_1776_48

private theorem cacheBlock_1824_85 :
    ∀ i ∈ List.range' 1824 85, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 1824) (m := 48) (n := 37) cacheBlock_1824_48 cacheBlock_1872_37

private theorem cacheBlock_0_192 :
    ∀ i ∈ List.range' 0 192, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 0) (m := 96) (n := 96) cacheBlock_0_96 cacheBlock_96_96

private theorem cacheBlock_192_192 :
    ∀ i ∈ List.range' 192 192, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 192) (m := 96) (n := 96) cacheBlock_192_96 cacheBlock_288_96

private theorem cacheBlock_384_192 :
    ∀ i ∈ List.range' 384 192, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 384) (m := 96) (n := 96) cacheBlock_384_96 cacheBlock_480_96

private theorem cacheBlock_576_192 :
    ∀ i ∈ List.range' 576 192, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 576) (m := 96) (n := 96) cacheBlock_576_96 cacheBlock_672_96

private theorem cacheBlock_768_192 :
    ∀ i ∈ List.range' 768 192, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 768) (m := 96) (n := 96) cacheBlock_768_96 cacheBlock_864_96

private theorem cacheBlock_960_192 :
    ∀ i ∈ List.range' 960 192, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 960) (m := 96) (n := 96) cacheBlock_960_96 cacheBlock_1056_96

private theorem cacheBlock_1152_192 :
    ∀ i ∈ List.range' 1152 192, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 1152) (m := 96) (n := 96) cacheBlock_1152_96 cacheBlock_1248_96

private theorem cacheBlock_1344_192 :
    ∀ i ∈ List.range' 1344 192, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 1344) (m := 96) (n := 96) cacheBlock_1344_96 cacheBlock_1440_96

private theorem cacheBlock_1536_192 :
    ∀ i ∈ List.range' 1536 192, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 1536) (m := 96) (n := 96) cacheBlock_1536_96 cacheBlock_1632_96

private theorem cacheBlock_1728_181 :
    ∀ i ∈ List.range' 1728 181, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 1728) (m := 96) (n := 85) cacheBlock_1728_96 cacheBlock_1824_85

private theorem cacheBlock_0_384 :
    ∀ i ∈ List.range' 0 384, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 0) (m := 192) (n := 192) cacheBlock_0_192 cacheBlock_192_192

private theorem cacheBlock_384_384 :
    ∀ i ∈ List.range' 384 384, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 384) (m := 192) (n := 192) cacheBlock_384_192 cacheBlock_576_192

private theorem cacheBlock_768_384 :
    ∀ i ∈ List.range' 768 384, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 768) (m := 192) (n := 192) cacheBlock_768_192 cacheBlock_960_192

private theorem cacheBlock_1152_384 :
    ∀ i ∈ List.range' 1152 384, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 1152) (m := 192) (n := 192) cacheBlock_1152_192 cacheBlock_1344_192

private theorem cacheBlock_1536_373 :
    ∀ i ∈ List.range' 1536 373, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 1536) (m := 192) (n := 181) cacheBlock_1536_192 cacheBlock_1728_181

private theorem cacheBlock_0_768 :
    ∀ i ∈ List.range' 0 768, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 0) (m := 384) (n := 384) cacheBlock_0_384 cacheBlock_384_384

private theorem cacheBlock_768_768 :
    ∀ i ∈ List.range' 768 768, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 768) (m := 384) (n := 384) cacheBlock_768_384 cacheBlock_1152_384

private theorem cacheBlock_0_1536 :
    ∀ i ∈ List.range' 0 1536, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 0) (m := 768) (n := 768) cacheBlock_0_768 cacheBlock_768_768

private theorem cacheBlock_0_1909 :
    ∀ i ∈ List.range' 0 1909, RangeValid (Data.rangeAt i) :=
  joinRanges (s := 0) (m := 1536) (n := 373) cacheBlock_0_1536 cacheBlock_1536_373

theorem projection_cache_valid : CacheValid := by
  unfold CacheValid
  have hsize : Data.rangeCount = 1909 := by decide +kernel
  rw [hsize, List.range_eq_range']
  exact cacheBlock_0_1909

private theorem rowsThree {P : Nat → Prop} {s : Nat}
    (ha : P s) (hb : P (s + 1)) (hc : P (s + 2)) :
    ∀ i ∈ List.range' s 3, P i := by
  intro i hi
  obtain ⟨hl, hu⟩ := List.mem_range'_1.mp hi
  have cases : i = s ∨ i = s + 1 ∨ i = s + 2 := by omega
  rcases cases with h | h | h
  · exact h ▸ ha
  · exact h ▸ hb
  · exact h ▸ hc

private theorem coverByChunks (i : Nat)
    (h0 : ∀ j ∈ List.range' 0 32, i < j → ¬related witness i j → PairCheck i j)
    (h32 : ∀ j ∈ List.range' 32 32, i < j → ¬related witness i j → PairCheck i j)
    (h64 : ∀ j ∈ List.range' 64 32, i < j → ¬related witness i j → PairCheck i j)
    (h96 : ∀ j ∈ List.range' 96 32, i < j → ¬related witness i j → PairCheck i j)
    (h128 : ∀ j ∈ List.range' 128 32, i < j → ¬related witness i j → PairCheck i j)
    (h160 : ∀ j ∈ List.range' 160 32, i < j → ¬related witness i j → PairCheck i j)
    (h192 : ∀ j ∈ List.range' 192 32, i < j → ¬related witness i j → PairCheck i j)
    (h224 : ∀ j ∈ List.range' 224 4, i < j → ¬related witness i j → PairCheck i j) : CoverageRow i := by
  unfold CoverageRow
  rw [List.range_eq_range']
  exact joinRanges (s := 0) (m := 32) (n := 196) h0 (joinRanges (s := 32) (m := 32) (n := 164) h32 (joinRanges (s := 64) (m := 32) (n := 132) h64 (joinRanges (s := 96) (m := 32) (n := 100) h96 (joinRanges (s := 128) (m := 32) (n := 68) h128 (joinRanges (s := 160) (m := 32) (n := 36) h160 (joinRanges (s := 192) (m := 32) (n := 4) h192 (h224)))))))

private theorem rowBlock_0_3 :
    ∀ i ∈ List.range' 0 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_3_3 :
    ∀ i ∈ List.range' 3 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_6_3 :
    ∀ i ∈ List.range' 6 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_9_3 :
    ∀ i ∈ List.range' 9 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_12_3 :
    ∀ i ∈ List.range' 12 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_15_3 :
    ∀ i ∈ List.range' 15 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_18_3 :
    ∀ i ∈ List.range' 18 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_21_3 :
    ∀ i ∈ List.range' 21 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_24_3 :
    ∀ i ∈ List.range' 24 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_27_3 :
    ∀ i ∈ List.range' 27 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_30_3 :
    ∀ i ∈ List.range' 30 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_33_3 :
    ∀ i ∈ List.range' 33 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_36_3 :
    ∀ i ∈ List.range' 36 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_39_3 :
    ∀ i ∈ List.range' 39 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_42_3 :
    ∀ i ∈ List.range' 42 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_45_3 :
    ∀ i ∈ List.range' 45 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_48_3 :
    ∀ i ∈ List.range' 48 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_51_3 :
    ∀ i ∈ List.range' 51 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_54_3 :
    ∀ i ∈ List.range' 54 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_57_3 :
    ∀ i ∈ List.range' 57 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_60_3 :
    ∀ i ∈ List.range' 60 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_63_3 :
    ∀ i ∈ List.range' 63 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_66_3 :
    ∀ i ∈ List.range' 66 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_69_3 :
    ∀ i ∈ List.range' 69 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_72_3 :
    ∀ i ∈ List.range' 72 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_75_3 :
    ∀ i ∈ List.range' 75 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_78_3 :
    ∀ i ∈ List.range' 78 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_81_3 :
    ∀ i ∈ List.range' 81 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_84_3 :
    ∀ i ∈ List.range' 84 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_87_3 :
    ∀ i ∈ List.range' 87 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_90_3 :
    ∀ i ∈ List.range' 90 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_93_3 :
    ∀ i ∈ List.range' 93 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_96_3 :
    ∀ i ∈ List.range' 96 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_99_3 :
    ∀ i ∈ List.range' 99 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_102_3 :
    ∀ i ∈ List.range' 102 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_105_3 :
    ∀ i ∈ List.range' 105 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_108_3 :
    ∀ i ∈ List.range' 108 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_111_3 :
    ∀ i ∈ List.range' 111 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_114_3 :
    ∀ i ∈ List.range' 114 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_117_3 :
    ∀ i ∈ List.range' 117 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_120_3 :
    ∀ i ∈ List.range' 120 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_123_3 :
    ∀ i ∈ List.range' 123 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_126_3 :
    ∀ i ∈ List.range' 126 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_129_3 :
    ∀ i ∈ List.range' 129 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_132_3 :
    ∀ i ∈ List.range' 132 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_135_3 :
    ∀ i ∈ List.range' 135 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_138_3 :
    ∀ i ∈ List.range' 138 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_141_3 :
    ∀ i ∈ List.range' 141 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_144_3 :
    ∀ i ∈ List.range' 144 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_147_3 :
    ∀ i ∈ List.range' 147 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_150_3 :
    ∀ i ∈ List.range' 150 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_153_3 :
    ∀ i ∈ List.range' 153 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_156_3 :
    ∀ i ∈ List.range' 156 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_159_3 :
    ∀ i ∈ List.range' 159 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_162_3 :
    ∀ i ∈ List.range' 162 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_165_3 :
    ∀ i ∈ List.range' 165 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_168_3 :
    ∀ i ∈ List.range' 168 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_171_3 :
    ∀ i ∈ List.range' 171 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_174_3 :
    ∀ i ∈ List.range' 174 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_177_3 :
    ∀ i ∈ List.range' 177 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_180_3 :
    ∀ i ∈ List.range' 180 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_183_3 :
    ∀ i ∈ List.range' 183 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_186_3 :
    ∀ i ∈ List.range' 186 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_189_3 :
    ∀ i ∈ List.range' 189 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_192_3 :
    ∀ i ∈ List.range' 192 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_195_3 :
    ∀ i ∈ List.range' 195 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_198_3 :
    ∀ i ∈ List.range' 198 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_201_3 :
    ∀ i ∈ List.range' 201 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_204_3 :
    ∀ i ∈ List.range' 204 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_207_3 :
    ∀ i ∈ List.range' 207 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_210_3 :
    ∀ i ∈ List.range' 210 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_213_3 :
    ∀ i ∈ List.range' 213 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_216_3 :
    ∀ i ∈ List.range' 216 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_219_3 :
    ∀ i ∈ List.range' 219 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_222_3 :
    ∀ i ∈ List.range' 222 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_225_3 :
    ∀ i ∈ List.range' 225 3, CoverageRow i := by
  apply rowsThree <;> apply coverByChunks <;> decide +kernel

private theorem rowBlock_0_6 :
    ∀ i ∈ List.range' 0 6, CoverageRow i :=
  joinRanges (s := 0) (m := 3) (n := 3) rowBlock_0_3 rowBlock_3_3

private theorem rowBlock_6_6 :
    ∀ i ∈ List.range' 6 6, CoverageRow i :=
  joinRanges (s := 6) (m := 3) (n := 3) rowBlock_6_3 rowBlock_9_3

private theorem rowBlock_12_6 :
    ∀ i ∈ List.range' 12 6, CoverageRow i :=
  joinRanges (s := 12) (m := 3) (n := 3) rowBlock_12_3 rowBlock_15_3

private theorem rowBlock_18_6 :
    ∀ i ∈ List.range' 18 6, CoverageRow i :=
  joinRanges (s := 18) (m := 3) (n := 3) rowBlock_18_3 rowBlock_21_3

private theorem rowBlock_24_6 :
    ∀ i ∈ List.range' 24 6, CoverageRow i :=
  joinRanges (s := 24) (m := 3) (n := 3) rowBlock_24_3 rowBlock_27_3

private theorem rowBlock_30_6 :
    ∀ i ∈ List.range' 30 6, CoverageRow i :=
  joinRanges (s := 30) (m := 3) (n := 3) rowBlock_30_3 rowBlock_33_3

private theorem rowBlock_36_6 :
    ∀ i ∈ List.range' 36 6, CoverageRow i :=
  joinRanges (s := 36) (m := 3) (n := 3) rowBlock_36_3 rowBlock_39_3

private theorem rowBlock_42_6 :
    ∀ i ∈ List.range' 42 6, CoverageRow i :=
  joinRanges (s := 42) (m := 3) (n := 3) rowBlock_42_3 rowBlock_45_3

private theorem rowBlock_48_6 :
    ∀ i ∈ List.range' 48 6, CoverageRow i :=
  joinRanges (s := 48) (m := 3) (n := 3) rowBlock_48_3 rowBlock_51_3

private theorem rowBlock_54_6 :
    ∀ i ∈ List.range' 54 6, CoverageRow i :=
  joinRanges (s := 54) (m := 3) (n := 3) rowBlock_54_3 rowBlock_57_3

private theorem rowBlock_60_6 :
    ∀ i ∈ List.range' 60 6, CoverageRow i :=
  joinRanges (s := 60) (m := 3) (n := 3) rowBlock_60_3 rowBlock_63_3

private theorem rowBlock_66_6 :
    ∀ i ∈ List.range' 66 6, CoverageRow i :=
  joinRanges (s := 66) (m := 3) (n := 3) rowBlock_66_3 rowBlock_69_3

private theorem rowBlock_72_6 :
    ∀ i ∈ List.range' 72 6, CoverageRow i :=
  joinRanges (s := 72) (m := 3) (n := 3) rowBlock_72_3 rowBlock_75_3

private theorem rowBlock_78_6 :
    ∀ i ∈ List.range' 78 6, CoverageRow i :=
  joinRanges (s := 78) (m := 3) (n := 3) rowBlock_78_3 rowBlock_81_3

private theorem rowBlock_84_6 :
    ∀ i ∈ List.range' 84 6, CoverageRow i :=
  joinRanges (s := 84) (m := 3) (n := 3) rowBlock_84_3 rowBlock_87_3

private theorem rowBlock_90_6 :
    ∀ i ∈ List.range' 90 6, CoverageRow i :=
  joinRanges (s := 90) (m := 3) (n := 3) rowBlock_90_3 rowBlock_93_3

private theorem rowBlock_96_6 :
    ∀ i ∈ List.range' 96 6, CoverageRow i :=
  joinRanges (s := 96) (m := 3) (n := 3) rowBlock_96_3 rowBlock_99_3

private theorem rowBlock_102_6 :
    ∀ i ∈ List.range' 102 6, CoverageRow i :=
  joinRanges (s := 102) (m := 3) (n := 3) rowBlock_102_3 rowBlock_105_3

private theorem rowBlock_108_6 :
    ∀ i ∈ List.range' 108 6, CoverageRow i :=
  joinRanges (s := 108) (m := 3) (n := 3) rowBlock_108_3 rowBlock_111_3

private theorem rowBlock_114_6 :
    ∀ i ∈ List.range' 114 6, CoverageRow i :=
  joinRanges (s := 114) (m := 3) (n := 3) rowBlock_114_3 rowBlock_117_3

private theorem rowBlock_120_6 :
    ∀ i ∈ List.range' 120 6, CoverageRow i :=
  joinRanges (s := 120) (m := 3) (n := 3) rowBlock_120_3 rowBlock_123_3

private theorem rowBlock_126_6 :
    ∀ i ∈ List.range' 126 6, CoverageRow i :=
  joinRanges (s := 126) (m := 3) (n := 3) rowBlock_126_3 rowBlock_129_3

private theorem rowBlock_132_6 :
    ∀ i ∈ List.range' 132 6, CoverageRow i :=
  joinRanges (s := 132) (m := 3) (n := 3) rowBlock_132_3 rowBlock_135_3

private theorem rowBlock_138_6 :
    ∀ i ∈ List.range' 138 6, CoverageRow i :=
  joinRanges (s := 138) (m := 3) (n := 3) rowBlock_138_3 rowBlock_141_3

private theorem rowBlock_144_6 :
    ∀ i ∈ List.range' 144 6, CoverageRow i :=
  joinRanges (s := 144) (m := 3) (n := 3) rowBlock_144_3 rowBlock_147_3

private theorem rowBlock_150_6 :
    ∀ i ∈ List.range' 150 6, CoverageRow i :=
  joinRanges (s := 150) (m := 3) (n := 3) rowBlock_150_3 rowBlock_153_3

private theorem rowBlock_156_6 :
    ∀ i ∈ List.range' 156 6, CoverageRow i :=
  joinRanges (s := 156) (m := 3) (n := 3) rowBlock_156_3 rowBlock_159_3

private theorem rowBlock_162_6 :
    ∀ i ∈ List.range' 162 6, CoverageRow i :=
  joinRanges (s := 162) (m := 3) (n := 3) rowBlock_162_3 rowBlock_165_3

private theorem rowBlock_168_6 :
    ∀ i ∈ List.range' 168 6, CoverageRow i :=
  joinRanges (s := 168) (m := 3) (n := 3) rowBlock_168_3 rowBlock_171_3

private theorem rowBlock_174_6 :
    ∀ i ∈ List.range' 174 6, CoverageRow i :=
  joinRanges (s := 174) (m := 3) (n := 3) rowBlock_174_3 rowBlock_177_3

private theorem rowBlock_180_6 :
    ∀ i ∈ List.range' 180 6, CoverageRow i :=
  joinRanges (s := 180) (m := 3) (n := 3) rowBlock_180_3 rowBlock_183_3

private theorem rowBlock_186_6 :
    ∀ i ∈ List.range' 186 6, CoverageRow i :=
  joinRanges (s := 186) (m := 3) (n := 3) rowBlock_186_3 rowBlock_189_3

private theorem rowBlock_192_6 :
    ∀ i ∈ List.range' 192 6, CoverageRow i :=
  joinRanges (s := 192) (m := 3) (n := 3) rowBlock_192_3 rowBlock_195_3

private theorem rowBlock_198_6 :
    ∀ i ∈ List.range' 198 6, CoverageRow i :=
  joinRanges (s := 198) (m := 3) (n := 3) rowBlock_198_3 rowBlock_201_3

private theorem rowBlock_204_6 :
    ∀ i ∈ List.range' 204 6, CoverageRow i :=
  joinRanges (s := 204) (m := 3) (n := 3) rowBlock_204_3 rowBlock_207_3

private theorem rowBlock_210_6 :
    ∀ i ∈ List.range' 210 6, CoverageRow i :=
  joinRanges (s := 210) (m := 3) (n := 3) rowBlock_210_3 rowBlock_213_3

private theorem rowBlock_216_6 :
    ∀ i ∈ List.range' 216 6, CoverageRow i :=
  joinRanges (s := 216) (m := 3) (n := 3) rowBlock_216_3 rowBlock_219_3

private theorem rowBlock_222_6 :
    ∀ i ∈ List.range' 222 6, CoverageRow i :=
  joinRanges (s := 222) (m := 3) (n := 3) rowBlock_222_3 rowBlock_225_3

private theorem rowBlock_0_12 :
    ∀ i ∈ List.range' 0 12, CoverageRow i :=
  joinRanges (s := 0) (m := 6) (n := 6) rowBlock_0_6 rowBlock_6_6

private theorem rowBlock_12_12 :
    ∀ i ∈ List.range' 12 12, CoverageRow i :=
  joinRanges (s := 12) (m := 6) (n := 6) rowBlock_12_6 rowBlock_18_6

private theorem rowBlock_24_12 :
    ∀ i ∈ List.range' 24 12, CoverageRow i :=
  joinRanges (s := 24) (m := 6) (n := 6) rowBlock_24_6 rowBlock_30_6

private theorem rowBlock_36_12 :
    ∀ i ∈ List.range' 36 12, CoverageRow i :=
  joinRanges (s := 36) (m := 6) (n := 6) rowBlock_36_6 rowBlock_42_6

private theorem rowBlock_48_12 :
    ∀ i ∈ List.range' 48 12, CoverageRow i :=
  joinRanges (s := 48) (m := 6) (n := 6) rowBlock_48_6 rowBlock_54_6

private theorem rowBlock_60_12 :
    ∀ i ∈ List.range' 60 12, CoverageRow i :=
  joinRanges (s := 60) (m := 6) (n := 6) rowBlock_60_6 rowBlock_66_6

private theorem rowBlock_72_12 :
    ∀ i ∈ List.range' 72 12, CoverageRow i :=
  joinRanges (s := 72) (m := 6) (n := 6) rowBlock_72_6 rowBlock_78_6

private theorem rowBlock_84_12 :
    ∀ i ∈ List.range' 84 12, CoverageRow i :=
  joinRanges (s := 84) (m := 6) (n := 6) rowBlock_84_6 rowBlock_90_6

private theorem rowBlock_96_12 :
    ∀ i ∈ List.range' 96 12, CoverageRow i :=
  joinRanges (s := 96) (m := 6) (n := 6) rowBlock_96_6 rowBlock_102_6

private theorem rowBlock_108_12 :
    ∀ i ∈ List.range' 108 12, CoverageRow i :=
  joinRanges (s := 108) (m := 6) (n := 6) rowBlock_108_6 rowBlock_114_6

private theorem rowBlock_120_12 :
    ∀ i ∈ List.range' 120 12, CoverageRow i :=
  joinRanges (s := 120) (m := 6) (n := 6) rowBlock_120_6 rowBlock_126_6

private theorem rowBlock_132_12 :
    ∀ i ∈ List.range' 132 12, CoverageRow i :=
  joinRanges (s := 132) (m := 6) (n := 6) rowBlock_132_6 rowBlock_138_6

private theorem rowBlock_144_12 :
    ∀ i ∈ List.range' 144 12, CoverageRow i :=
  joinRanges (s := 144) (m := 6) (n := 6) rowBlock_144_6 rowBlock_150_6

private theorem rowBlock_156_12 :
    ∀ i ∈ List.range' 156 12, CoverageRow i :=
  joinRanges (s := 156) (m := 6) (n := 6) rowBlock_156_6 rowBlock_162_6

private theorem rowBlock_168_12 :
    ∀ i ∈ List.range' 168 12, CoverageRow i :=
  joinRanges (s := 168) (m := 6) (n := 6) rowBlock_168_6 rowBlock_174_6

private theorem rowBlock_180_12 :
    ∀ i ∈ List.range' 180 12, CoverageRow i :=
  joinRanges (s := 180) (m := 6) (n := 6) rowBlock_180_6 rowBlock_186_6

private theorem rowBlock_192_12 :
    ∀ i ∈ List.range' 192 12, CoverageRow i :=
  joinRanges (s := 192) (m := 6) (n := 6) rowBlock_192_6 rowBlock_198_6

private theorem rowBlock_204_12 :
    ∀ i ∈ List.range' 204 12, CoverageRow i :=
  joinRanges (s := 204) (m := 6) (n := 6) rowBlock_204_6 rowBlock_210_6

private theorem rowBlock_216_12 :
    ∀ i ∈ List.range' 216 12, CoverageRow i :=
  joinRanges (s := 216) (m := 6) (n := 6) rowBlock_216_6 rowBlock_222_6

private theorem rowBlock_0_24 :
    ∀ i ∈ List.range' 0 24, CoverageRow i :=
  joinRanges (s := 0) (m := 12) (n := 12) rowBlock_0_12 rowBlock_12_12

private theorem rowBlock_24_24 :
    ∀ i ∈ List.range' 24 24, CoverageRow i :=
  joinRanges (s := 24) (m := 12) (n := 12) rowBlock_24_12 rowBlock_36_12

private theorem rowBlock_48_24 :
    ∀ i ∈ List.range' 48 24, CoverageRow i :=
  joinRanges (s := 48) (m := 12) (n := 12) rowBlock_48_12 rowBlock_60_12

private theorem rowBlock_72_24 :
    ∀ i ∈ List.range' 72 24, CoverageRow i :=
  joinRanges (s := 72) (m := 12) (n := 12) rowBlock_72_12 rowBlock_84_12

private theorem rowBlock_96_24 :
    ∀ i ∈ List.range' 96 24, CoverageRow i :=
  joinRanges (s := 96) (m := 12) (n := 12) rowBlock_96_12 rowBlock_108_12

private theorem rowBlock_120_24 :
    ∀ i ∈ List.range' 120 24, CoverageRow i :=
  joinRanges (s := 120) (m := 12) (n := 12) rowBlock_120_12 rowBlock_132_12

private theorem rowBlock_144_24 :
    ∀ i ∈ List.range' 144 24, CoverageRow i :=
  joinRanges (s := 144) (m := 12) (n := 12) rowBlock_144_12 rowBlock_156_12

private theorem rowBlock_168_24 :
    ∀ i ∈ List.range' 168 24, CoverageRow i :=
  joinRanges (s := 168) (m := 12) (n := 12) rowBlock_168_12 rowBlock_180_12

private theorem rowBlock_192_24 :
    ∀ i ∈ List.range' 192 24, CoverageRow i :=
  joinRanges (s := 192) (m := 12) (n := 12) rowBlock_192_12 rowBlock_204_12

private theorem rowBlock_0_48 :
    ∀ i ∈ List.range' 0 48, CoverageRow i :=
  joinRanges (s := 0) (m := 24) (n := 24) rowBlock_0_24 rowBlock_24_24

private theorem rowBlock_48_48 :
    ∀ i ∈ List.range' 48 48, CoverageRow i :=
  joinRanges (s := 48) (m := 24) (n := 24) rowBlock_48_24 rowBlock_72_24

private theorem rowBlock_96_48 :
    ∀ i ∈ List.range' 96 48, CoverageRow i :=
  joinRanges (s := 96) (m := 24) (n := 24) rowBlock_96_24 rowBlock_120_24

private theorem rowBlock_144_48 :
    ∀ i ∈ List.range' 144 48, CoverageRow i :=
  joinRanges (s := 144) (m := 24) (n := 24) rowBlock_144_24 rowBlock_168_24

private theorem rowBlock_192_36 :
    ∀ i ∈ List.range' 192 36, CoverageRow i :=
  joinRanges (s := 192) (m := 24) (n := 12) rowBlock_192_24 rowBlock_216_12

private theorem rowBlock_0_96 :
    ∀ i ∈ List.range' 0 96, CoverageRow i :=
  joinRanges (s := 0) (m := 48) (n := 48) rowBlock_0_48 rowBlock_48_48

private theorem rowBlock_96_96 :
    ∀ i ∈ List.range' 96 96, CoverageRow i :=
  joinRanges (s := 96) (m := 48) (n := 48) rowBlock_96_48 rowBlock_144_48

private theorem rowBlock_0_192 :
    ∀ i ∈ List.range' 0 192, CoverageRow i :=
  joinRanges (s := 0) (m := 96) (n := 96) rowBlock_0_96 rowBlock_96_96

private theorem rowBlock_0_228 :
    ∀ i ∈ List.range' 0 228, CoverageRow i :=
  joinRanges (s := 0) (m := 192) (n := 36) rowBlock_0_192 rowBlock_192_36

theorem projection_coverage_rows : ∀ i ∈ List.range 228, CoverageRow i := by
  rw [List.range_eq_range']
  exact rowBlock_0_228

end

end PerkelCertificate
