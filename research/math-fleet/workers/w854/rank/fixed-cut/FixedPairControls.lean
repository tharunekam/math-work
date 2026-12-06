import IndexedTable

/-! Full semiprime terms at distinct representative trajectory anchors. -/

namespace W854.FixedPairControls
open CompactRank10425Wheel W854.IndexedPairs W854.IndexedTable

private abbrev table := WheelTableA10425.fast
private abbrev test := WheelTableA10425.prime

private def b23 : List (ℕ × ℕ) := [(23557,2618),(23561,2619),(23563,2620),(23567,2621),(23581,2622),(23593,2623),(23599,2624),(23603,2625),(23609,2626),(23623,2627),(23627,2628),(23629,2629),(23633,2630),(23663,2631),(23669,2632),(23671,2633),(23677,2634),(23687,2635),(23689,2636),(23719,2637),(23741,2638),(23743,2639),(23747,2640),(23753,2641),(23761,2642),(23767,2643),(23773,2644),(23789,2645),(23801,2646),(23813,2647),(23819,2648),(23827,2649),(23831,2650),(23833,2651),(23857,2652),(23869,2653),(23873,2654),(23879,2655),(23887,2656),(23893,2657),(23899,2658),(23909,2659),(23911,2660),(23917,2661),(23929,2662),(23957,2663),(23971,2664),(23977,2665),(23981,2666),(23993,2667),(24001,2668),(24007,2669),(24019,2670),(24023,2671),(24029,2672),(24043,2673),(24049,2674),(24061,2675),(24071,2676),(24077,2677),(24083,2678),(24091,2679),(24097,2680),(24103,2681),(24107,2682),(24109,2683),(24113,2684),(24121,2685),(24133,2686),(24137,2687),(24151,2688),(24169,2689),(24179,2690),(24181,2691),(24197,2692),(24203,2693),(24223,2694),(24229,2695),(24239,2696),(24247,2697),(24251,2698),(24281,2699),(24317,2700),(24329,2701),(24337,2702),(24359,2703),(24371,2704),(24373,2705),(24379,2706),(24391,2707),(24407,2708),(24413,2709),(24419,2710),(24421,2711),(24439,2712),(24443,2713),(24469,2714),(24473,2715),(24481,2716),(24499,2717),(24509,2718),(24517,2719),(24527,2720),(24533,2721),(24547,2722),(24551,2723),(24571,2724)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem e23 : encode table test (List.range' 23552 1024) = b23 := by decide +kernel
private def prefix24 := prefix23 ++ b23
private theorem eprefix24 : encode table test (List.range' 0 24576) = prefix24 :=
  encode_interval_join table test 0 23552 1024 _ _ eprefix23 e23

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem pairs51187403 : semiprimePart table test 51187403 838 0 (7154+1) = 1166434 :=
  to_semiprime table test 51187403 838 7154 7168 1166434 (by decide) eprefix7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem pairs330342688 : semiprimePart table test 330342688 838 0 (18175+1) = 9813922 :=
  to_semiprime table test 330342688 838 18175 18432 9813922 (by decide) eprefix18 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem pairs590237761 : semiprimePart table test 590237761 838 0 (24294+1) = 18490728 :=
  to_semiprime table test 590237761 838 24294 24576 18490728 (by decide) eprefix24 (by decide +kernel)

end W854.FixedPairControls

#print axioms W854.FixedPairControls.pairs51187403
#print axioms W854.FixedPairControls.pairs330342688
#print axioms W854.FixedPairControls.pairs590237761
