import PrimeElevenClique

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Erdos132.PrimeElevenClique

theorem page_0 : page 0 16 = true := by decide +kernel
theorem page_16 : page 16 16 = true := by decide +kernel
theorem page_32 : page 32 16 = true := by decide +kernel
theorem page_48 : page 48 16 = true := by decide +kernel
theorem page_64 : page 64 16 = true := by decide +kernel
theorem page_80 : page 80 16 = true := by decide +kernel
theorem page_96 : page 96 16 = true := by decide +kernel
theorem page_112 : page 112 16 = true := by decide +kernel
theorem page_128 : page 128 16 = true := by decide +kernel
theorem page_144 : page 144 16 = true := by decide +kernel
theorem page_160 : page 160 16 = true := by decide +kernel
theorem page_176 : page 176 16 = true := by decide +kernel
theorem page_192 : page 192 16 = true := by decide +kernel
theorem page_208 : page 208 16 = true := by decide +kernel
theorem page_224 : page 224 16 = true := by decide +kernel
theorem page_240 : page 240 16 = true := by decide +kernel
theorem page_256 : page 256 16 = true := by decide +kernel
theorem page_272 : page 272 16 = true := by decide +kernel
theorem page_288 : page 288 16 = true := by decide +kernel
theorem page_304 : page 304 16 = true := by decide +kernel
theorem page_320 : page 320 16 = true := by decide +kernel
theorem page_336 : page 336 16 = true := by decide +kernel
theorem page_352 : page 352 16 = true := by decide +kernel
theorem page_368 : page 368 16 = true := by decide +kernel
theorem page_384 : page 384 16 = true := by decide +kernel
theorem page_400 : page 400 16 = true := by decide +kernel
theorem page_416 : page 416 16 = true := by decide +kernel
theorem page_432 : page 432 16 = true := by decide +kernel
theorem page_448 : page 448 16 = true := by decide +kernel
theorem page_464 : page 464 16 = true := by decide +kernel
theorem page_480 : page 480 16 = true := by decide +kernel
theorem page_496 : page 496 16 = true := by decide +kernel
theorem page_512 : page 512 16 = true := by decide +kernel
theorem page_528 : page 528 16 = true := by decide +kernel
theorem page_544 : page 544 16 = true := by decide +kernel
theorem page_560 : page 560 16 = true := by decide +kernel
theorem page_576 : page 576 16 = true := by decide +kernel
theorem page_592 : page 592 16 = true := by decide +kernel
theorem page_608 : page 608 16 = true := by decide +kernel
theorem page_624 : page 624 16 = true := by decide +kernel
theorem page_640 : page 640 16 = true := by decide +kernel
theorem page_656 : page 656 16 = true := by decide +kernel
theorem page_672 : page 672 16 = true := by decide +kernel
theorem page_688 : page 688 16 = true := by decide +kernel
theorem page_704 : page 704 16 = true := by decide +kernel
theorem page_720 : page 720 16 = true := by decide +kernel
theorem page_736 : page 736 16 = true := by decide +kernel
theorem page_752 : page 752 16 = true := by decide +kernel
theorem page_768 : page 768 16 = true := by decide +kernel
theorem page_784 : page 784 16 = true := by decide +kernel
theorem page_800 : page 800 16 = true := by decide +kernel
theorem page_816 : page 816 16 = true := by decide +kernel
theorem page_832 : page 832 16 = true := by decide +kernel
theorem page_848 : page 848 16 = true := by decide +kernel
theorem page_864 : page 864 16 = true := by decide +kernel
theorem page_880 : page 880 16 = true := by decide +kernel
theorem page_896 : page 896 16 = true := by decide +kernel
theorem page_912 : page 912 16 = true := by decide +kernel
theorem page_928 : page 928 16 = true := by decide +kernel
theorem page_944 : page 944 16 = true := by decide +kernel
theorem page_960 : page 960 16 = true := by decide +kernel
theorem page_976 : page 976 16 = true := by decide +kernel
theorem page_992 : page 992 16 = true := by decide +kernel
theorem page_1008 : page 1008 16 = true := by decide +kernel

private theorem from_page {b start count : Nat} (lo : start ≤ b) (hi : b < start + count)
    (valid : page start count = true) : accepted b = true := by
  have member : b-start ∈ List.range count := List.mem_range.mpr (by omega)
  have equality : start+(b-start)=b := by omega
  have result := List.all_eq_true.mp valid (b-start) member
  simpa only [equality] using result

theorem all_accepted (b : Nat) (bound : b < 1024) : accepted b = true := by
  by_cases cut_512 : b < 512
  ·
    by_cases cut_256 : b < 256
    ·
      by_cases cut_128 : b < 128
      ·
        by_cases cut_64 : b < 64
        ·
          by_cases cut_32 : b < 32
          ·
            by_cases cut_16 : b < 16
            ·
              exact from_page (start := 0) (count := 16) (by omega) (by omega) page_0
            ·
              exact from_page (start := 16) (count := 16) (by omega) (by omega) page_16
          ·
            by_cases cut_48 : b < 48
            ·
              exact from_page (start := 32) (count := 16) (by omega) (by omega) page_32
            ·
              exact from_page (start := 48) (count := 16) (by omega) (by omega) page_48
        ·
          by_cases cut_96 : b < 96
          ·
            by_cases cut_80 : b < 80
            ·
              exact from_page (start := 64) (count := 16) (by omega) (by omega) page_64
            ·
              exact from_page (start := 80) (count := 16) (by omega) (by omega) page_80
          ·
            by_cases cut_112 : b < 112
            ·
              exact from_page (start := 96) (count := 16) (by omega) (by omega) page_96
            ·
              exact from_page (start := 112) (count := 16) (by omega) (by omega) page_112
      ·
        by_cases cut_192 : b < 192
        ·
          by_cases cut_160 : b < 160
          ·
            by_cases cut_144 : b < 144
            ·
              exact from_page (start := 128) (count := 16) (by omega) (by omega) page_128
            ·
              exact from_page (start := 144) (count := 16) (by omega) (by omega) page_144
          ·
            by_cases cut_176 : b < 176
            ·
              exact from_page (start := 160) (count := 16) (by omega) (by omega) page_160
            ·
              exact from_page (start := 176) (count := 16) (by omega) (by omega) page_176
        ·
          by_cases cut_224 : b < 224
          ·
            by_cases cut_208 : b < 208
            ·
              exact from_page (start := 192) (count := 16) (by omega) (by omega) page_192
            ·
              exact from_page (start := 208) (count := 16) (by omega) (by omega) page_208
          ·
            by_cases cut_240 : b < 240
            ·
              exact from_page (start := 224) (count := 16) (by omega) (by omega) page_224
            ·
              exact from_page (start := 240) (count := 16) (by omega) (by omega) page_240
    ·
      by_cases cut_384 : b < 384
      ·
        by_cases cut_320 : b < 320
        ·
          by_cases cut_288 : b < 288
          ·
            by_cases cut_272 : b < 272
            ·
              exact from_page (start := 256) (count := 16) (by omega) (by omega) page_256
            ·
              exact from_page (start := 272) (count := 16) (by omega) (by omega) page_272
          ·
            by_cases cut_304 : b < 304
            ·
              exact from_page (start := 288) (count := 16) (by omega) (by omega) page_288
            ·
              exact from_page (start := 304) (count := 16) (by omega) (by omega) page_304
        ·
          by_cases cut_352 : b < 352
          ·
            by_cases cut_336 : b < 336
            ·
              exact from_page (start := 320) (count := 16) (by omega) (by omega) page_320
            ·
              exact from_page (start := 336) (count := 16) (by omega) (by omega) page_336
          ·
            by_cases cut_368 : b < 368
            ·
              exact from_page (start := 352) (count := 16) (by omega) (by omega) page_352
            ·
              exact from_page (start := 368) (count := 16) (by omega) (by omega) page_368
      ·
        by_cases cut_448 : b < 448
        ·
          by_cases cut_416 : b < 416
          ·
            by_cases cut_400 : b < 400
            ·
              exact from_page (start := 384) (count := 16) (by omega) (by omega) page_384
            ·
              exact from_page (start := 400) (count := 16) (by omega) (by omega) page_400
          ·
            by_cases cut_432 : b < 432
            ·
              exact from_page (start := 416) (count := 16) (by omega) (by omega) page_416
            ·
              exact from_page (start := 432) (count := 16) (by omega) (by omega) page_432
        ·
          by_cases cut_480 : b < 480
          ·
            by_cases cut_464 : b < 464
            ·
              exact from_page (start := 448) (count := 16) (by omega) (by omega) page_448
            ·
              exact from_page (start := 464) (count := 16) (by omega) (by omega) page_464
          ·
            by_cases cut_496 : b < 496
            ·
              exact from_page (start := 480) (count := 16) (by omega) (by omega) page_480
            ·
              exact from_page (start := 496) (count := 16) (by omega) (by omega) page_496
  ·
    by_cases cut_768 : b < 768
    ·
      by_cases cut_640 : b < 640
      ·
        by_cases cut_576 : b < 576
        ·
          by_cases cut_544 : b < 544
          ·
            by_cases cut_528 : b < 528
            ·
              exact from_page (start := 512) (count := 16) (by omega) (by omega) page_512
            ·
              exact from_page (start := 528) (count := 16) (by omega) (by omega) page_528
          ·
            by_cases cut_560 : b < 560
            ·
              exact from_page (start := 544) (count := 16) (by omega) (by omega) page_544
            ·
              exact from_page (start := 560) (count := 16) (by omega) (by omega) page_560
        ·
          by_cases cut_608 : b < 608
          ·
            by_cases cut_592 : b < 592
            ·
              exact from_page (start := 576) (count := 16) (by omega) (by omega) page_576
            ·
              exact from_page (start := 592) (count := 16) (by omega) (by omega) page_592
          ·
            by_cases cut_624 : b < 624
            ·
              exact from_page (start := 608) (count := 16) (by omega) (by omega) page_608
            ·
              exact from_page (start := 624) (count := 16) (by omega) (by omega) page_624
      ·
        by_cases cut_704 : b < 704
        ·
          by_cases cut_672 : b < 672
          ·
            by_cases cut_656 : b < 656
            ·
              exact from_page (start := 640) (count := 16) (by omega) (by omega) page_640
            ·
              exact from_page (start := 656) (count := 16) (by omega) (by omega) page_656
          ·
            by_cases cut_688 : b < 688
            ·
              exact from_page (start := 672) (count := 16) (by omega) (by omega) page_672
            ·
              exact from_page (start := 688) (count := 16) (by omega) (by omega) page_688
        ·
          by_cases cut_736 : b < 736
          ·
            by_cases cut_720 : b < 720
            ·
              exact from_page (start := 704) (count := 16) (by omega) (by omega) page_704
            ·
              exact from_page (start := 720) (count := 16) (by omega) (by omega) page_720
          ·
            by_cases cut_752 : b < 752
            ·
              exact from_page (start := 736) (count := 16) (by omega) (by omega) page_736
            ·
              exact from_page (start := 752) (count := 16) (by omega) (by omega) page_752
    ·
      by_cases cut_896 : b < 896
      ·
        by_cases cut_832 : b < 832
        ·
          by_cases cut_800 : b < 800
          ·
            by_cases cut_784 : b < 784
            ·
              exact from_page (start := 768) (count := 16) (by omega) (by omega) page_768
            ·
              exact from_page (start := 784) (count := 16) (by omega) (by omega) page_784
          ·
            by_cases cut_816 : b < 816
            ·
              exact from_page (start := 800) (count := 16) (by omega) (by omega) page_800
            ·
              exact from_page (start := 816) (count := 16) (by omega) (by omega) page_816
        ·
          by_cases cut_864 : b < 864
          ·
            by_cases cut_848 : b < 848
            ·
              exact from_page (start := 832) (count := 16) (by omega) (by omega) page_832
            ·
              exact from_page (start := 848) (count := 16) (by omega) (by omega) page_848
          ·
            by_cases cut_880 : b < 880
            ·
              exact from_page (start := 864) (count := 16) (by omega) (by omega) page_864
            ·
              exact from_page (start := 880) (count := 16) (by omega) (by omega) page_880
      ·
        by_cases cut_960 : b < 960
        ·
          by_cases cut_928 : b < 928
          ·
            by_cases cut_912 : b < 912
            ·
              exact from_page (start := 896) (count := 16) (by omega) (by omega) page_896
            ·
              exact from_page (start := 912) (count := 16) (by omega) (by omega) page_912
          ·
            by_cases cut_944 : b < 944
            ·
              exact from_page (start := 928) (count := 16) (by omega) (by omega) page_928
            ·
              exact from_page (start := 944) (count := 16) (by omega) (by omega) page_944
        ·
          by_cases cut_992 : b < 992
          ·
            by_cases cut_976 : b < 976
            ·
              exact from_page (start := 960) (count := 16) (by omega) (by omega) page_960
            ·
              exact from_page (start := 976) (count := 16) (by omega) (by omega) page_976
          ·
            by_cases cut_1008 : b < 1008
            ·
              exact from_page (start := 992) (count := 16) (by omega) (by omega) page_992
            ·
              exact from_page (start := 1008) (count := 16) (by omega) (by omega) page_1008

/-- A normalized represented clique of the target size must be the all-diagonal eleven case. -/
theorem measured_clique {b : Nat} (small : b < 1024) (one : b.testBit 0 = true)
    (few : hueCount b ≤ 5) (l : List Site) (size : l.length = target (hueCount b)-2)
    (in_chart : l.Sublist (candidates b))
    (pairs : l.Pairwise fun x y => compatible b x y = true) :
    hueCount b = 5 ∧ ∀ x ∈ l, offLine x = false := by
  have ok : clique b (hueCount b == 5) (target (hueCount b)-2) false (candidates b) = true := by
    simpa [accepted,one,few] using all_accepted b small
  obtain ⟨h,_,all⟩ := clique_sound b _ _ false (candidates b) l size in_chart pairs ok
  exact ⟨by simpa using h, all⟩

#print axioms all_accepted
#print axioms measured_clique
end Erdos132.PrimeElevenClique
