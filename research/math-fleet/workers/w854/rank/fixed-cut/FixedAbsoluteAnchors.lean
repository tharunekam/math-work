import FixedRoughAnchors
import SharedRanks
import IndexedTable

/-! Absolute prime ranks for every anchor in the W854 8191-cut lower trajectory.
The 838-cut physical sieve uses 144 odd primes. The semiprime correction uses
the certified wheel rank through 710000 and the reusable indexed prime lists
of W854. The Meissel count and the source contributors are cited in SharedRanks. -/

namespace W854.FixedAnchors
open H2SegT CompactRank10425Wheel W854.IndexedPairs W854.IndexedTable

private abbrev table := WheelTableA10425.fast
private abbrev test := WheelTableA10425.prime

private def b23 : List (ℕ × ℕ) := [(23557,2618),(23561,2619),(23563,2620),(23567,2621),(23581,2622),(23593,2623),(23599,2624),(23603,2625),(23609,2626),(23623,2627),(23627,2628),(23629,2629),(23633,2630),(23663,2631),(23669,2632),(23671,2633),(23677,2634),(23687,2635),(23689,2636),(23719,2637),(23741,2638),(23743,2639),(23747,2640),(23753,2641),(23761,2642),(23767,2643),(23773,2644),(23789,2645),(23801,2646),(23813,2647),(23819,2648),(23827,2649),(23831,2650),(23833,2651),(23857,2652),(23869,2653),(23873,2654),(23879,2655),(23887,2656),(23893,2657),(23899,2658),(23909,2659),(23911,2660),(23917,2661),(23929,2662),(23957,2663),(23971,2664),(23977,2665),(23981,2666),(23993,2667),(24001,2668),(24007,2669),(24019,2670),(24023,2671),(24029,2672),(24043,2673),(24049,2674),(24061,2675),(24071,2676),(24077,2677),(24083,2678),(24091,2679),(24097,2680),(24103,2681),(24107,2682),(24109,2683),(24113,2684),(24121,2685),(24133,2686),(24137,2687),(24151,2688),(24169,2689),(24179,2690),(24181,2691),(24197,2692),(24203,2693),(24223,2694),(24229,2695),(24239,2696),(24247,2697),(24251,2698),(24281,2699),(24317,2700),(24329,2701),(24337,2702),(24359,2703),(24371,2704),(24373,2705),(24379,2706),(24391,2707),(24407,2708),(24413,2709),(24419,2710),(24421,2711),(24439,2712),(24443,2713),(24469,2714),(24473,2715),(24481,2716),(24499,2717),(24509,2718),(24517,2719),(24527,2720),(24533,2721),(24547,2722),(24551,2723),(24571,2724)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem e23 : encode table test (List.range' 23552 1024) = b23 := by decide +kernel
private def prefix24 := prefix23 ++ b23
private theorem eprefix24 : encode table test (List.range' 0 24576) = prefix24 :=
  encode_interval_join table test 0 23552 1024 _ _ eprefix23 e23

private theorem cutRank : table 838 = 145 := by decide +kernel

private theorem derive (x z rough pairs rank n : ℕ) {ps : List (ℕ × ℕ)}
    (encoded : encode table test (List.range' 0 n) = ps)
    (bounds : 838 ≤ x ∧ x < 839^3 ∧ x < (z+1)^2 ∧ z*z ≤ x ∧ z ≤ 710000 ∧ x/839 ≤ 710000 ∧ z+1 ≤ n)
    (sieved : Fc 839 ((x+1)/2) = rough)
    (counted : currentSum table x 838 z ps = pairs)
    (balance : 1+rank+pairs = rough+145) : Nat.primeCounting x = rank := by
  obtain ⟨start, cube, upper, lower, small, quotient, length⟩ := bounds
  apply W854.FixedCut.from_fixed_cut table test WheelTableA10425.fast_correct WheelTableA10425.prime_ok
    (by decide : 2 ≤ 838) start cube upper lower (by decide) small quotient sieved
    (to_semiprime table test x 838 z n pairs length encoded counted)
  simpa only [cutRank] using balance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank286166 : Nat.primeCounting 286166 = 24931 :=
  derive 286166 534 24787 0 24931 1024
    eprefix1 (by decide) W854.FixedRough.rough286166 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank685062 : Nat.primeCounting 685062 = 55438 :=
  derive 685062 827 55294 0 55438 1024
    eprefix1 (by decide) W854.FixedRough.rough685062 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank33629361 : Nat.primeCounting 33629361 = 2067989 :=
  derive 33629361 5799 2767187 699342 2067989 6144
    eprefix6 (by decide) W854.FixedRough.rough33629361 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank36764144 : Nat.primeCounting 36764144 = 2248156 :=
  derive 36764144 6063 3028719 780707 2248156 6144
    eprefix6 (by decide) W854.FixedRough.rough36764144 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank39826983 : Nat.primeCounting 39826983 = 2423822 :=
  derive 39826983 6310 3284645 860967 2423822 7168
    eprefix7 (by decide) W854.FixedRough.rough39826983 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank51187403 : Nat.primeCounting 51187403 = 3068008 :=
  derive 51187403 7154 4234298 1166434 3068008 7168
    eprefix7 (by decide) W854.FixedRough.rough51187403 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank94085016 : Nat.primeCounting 94085016 = 5439807 :=
  derive 94085016 9699 7826718 2387055 5439807 10240
    eprefix10 (by decide) W854.FixedRough.rough94085016 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank94085731 : Nat.primeCounting 94085731 = 5439846 :=
  derive 94085731 9699 7826776 2387074 5439846 10240
    eprefix10 (by decide) W854.FixedRough.rough94085731 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank102819660 : Nat.primeCounting 102819660 = 5914512 :=
  derive 102819660 10140 8558756 2644388 5914512 10240
    eprefix10 (by decide) W854.FixedRough.rough102819660 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank109391712 : Nat.primeCounting 109391712 = 6270330 :=
  derive 109391712 10459 9109653 2839467 6270330 11264
    eprefix11 (by decide) W854.FixedRough.rough109391712 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank115796436 : Nat.primeCounting 115796436 = 6615540 :=
  derive 115796436 10760 9646344 3030948 6615540 11264
    eprefix11 (by decide) W854.FixedRough.rough115796436 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank118537034 : Nat.primeCounting 118537034 = 6763130 :=
  derive 118537034 10887 9876112 3113126 6763130 11264
    eprefix11 (by decide) W854.FixedRough.rough118537034 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank122010216 : Nat.primeCounting 122010216 = 6949592 :=
  derive 122010216 11045 10167203 3217755 6949592 11264
    eprefix11 (by decide) W854.FixedRough.rough122010216 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank128023152 : Nat.primeCounting 128023152 = 7272283 :=
  derive 128023152 11314 10671197 3399058 7272283 12288
    eprefix12 (by decide) W854.FixedRough.rough128023152 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank132752131 : Nat.primeCounting 132752131 = 7525340 :=
  derive 132752131 11521 11067674 3542478 7525340 12288
    eprefix12 (by decide) W854.FixedRough.rough132752131 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank139423848 : Nat.primeCounting 139423848 = 7881420 :=
  derive 139423848 11807 11626831 3745555 7881420 12288
    eprefix12 (by decide) W854.FixedRough.rough139423848 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank144796056 : Nat.primeCounting 144796056 = 8167803 :=
  derive 144796056 12033 12077246 3909587 8167803 12288
    eprefix12 (by decide) W854.FixedRough.rough144796056 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank149950950 : Nat.primeCounting 149950950 = 8441844 :=
  derive 149950950 12245 12509144 4067444 8441844 12288
    eprefix12 (by decide) W854.FixedRough.rough149950950 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank154883688 : Nat.primeCounting 154883688 = 8703394 :=
  derive 154883688 12445 12922497 4219247 8703394 13312
    eprefix13 (by decide) W854.FixedRough.rough154883688 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank159591588 : Nat.primeCounting 159591588 = 8952789 :=
  derive 159591588 12632 13317051 4364406 8952789 13312
    eprefix13 (by decide) W854.FixedRough.rough159591588 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank168357858 : Nat.primeCounting 168357858 = 9416324 :=
  derive 168357858 12975 14051771 4635591 9416324 13312
    eprefix13 (by decide) W854.FixedRough.rough168357858 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank172424328 : Nat.primeCounting 172424328 = 9631078 :=
  derive 172424328 13131 14392646 4761712 9631078 13312
    eprefix13 (by decide) W854.FixedRough.rough172424328 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank176289900 : Nat.primeCounting 176289900 = 9834818 :=
  derive 176289900 13277 14716612 4881938 9834818 13312
    eprefix13 (by decide) W854.FixedRough.rough176289900 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank179957220 : Nat.primeCounting 179957220 = 10028100 :=
  derive 179957220 13414 15024085 4996129 10028100 14336
    eprefix14 (by decide) W854.FixedRough.rough179957220 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank183436296 : Nat.primeCounting 183436296 = 10210544 :=
  derive 183436296 13543 15315360 5104960 10210544 14336
    eprefix14 (by decide) W854.FixedRough.rough183436296 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank186720288 : Nat.primeCounting 186720288 = 10383386 :=
  derive 186720288 13664 15590672 5207430 10383386 14336
    eprefix14 (by decide) W854.FixedRough.rough186720288 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank189831444 : Nat.primeCounting 189831444 = 10546566 :=
  derive 189831444 13777 15851337 5304915 10546566 14336
    eprefix14 (by decide) W854.FixedRough.rough189831444 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank195537822 : Nat.primeCounting 195537822 = 10845641 :=
  derive 195537822 13983 16329566 5484069 10845641 14336
    eprefix14 (by decide) W854.FixedRough.rough195537822 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank198152034 : Nat.primeCounting 198152034 = 10982164 :=
  derive 198152034 14076 16548441 5566421 10982164 14336
    eprefix14 (by decide) W854.FixedRough.rough198152034 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank221015415 : Nat.primeCounting 221015415 = 12175327 :=
  derive 221015415 14866 18463765 6288582 12175327 15360
    eprefix15 (by decide) W854.FixedRough.rough221015415 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank230605566 : Nat.primeCounting 230605566 = 12674045 :=
  derive 230605566 15185 19267125 6593224 12674045 15360
    eprefix15 (by decide) W854.FixedRough.rough230605566 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank233251278 : Nat.primeCounting 233251278 = 12811351 :=
  derive 233251278 15272 19488734 6677527 12811351 15360
    eprefix15 (by decide) W854.FixedRough.rough233251278 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank234868542 : Nat.primeCounting 234868542 = 12895230 :=
  derive 234868542 15325 19624170 6729084 12895230 15360
    eprefix15 (by decide) W854.FixedRough.rough234868542 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank236360598 : Nat.primeCounting 236360598 = 12972685 :=
  derive 236360598 15374 19749158 6776617 12972685 16384
    eprefix16 (by decide) W854.FixedRough.rough236360598 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank236806008 : Nat.primeCounting 236806008 = 12995744 :=
  derive 236806008 15388 19786437 6790837 12995744 16384
    eprefix16 (by decide) W854.FixedRough.rough236806008 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237087762 : Nat.primeCounting 237087762 = 13010442 :=
  derive 237087762 15397 19810072 6799774 13010442 16384
    eprefix16 (by decide) W854.FixedRough.rough237087762 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237266592 : Nat.primeCounting 237266592 = 13019751 :=
  derive 237266592 15403 19825061 6805454 13019751 16384
    eprefix16 (by decide) W854.FixedRough.rough237266592 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237377904 : Nat.primeCounting 237377904 = 13025497 :=
  derive 237377904 15407 19834425 6809072 13025497 16384
    eprefix16 (by decide) W854.FixedRough.rough237377904 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237446772 : Nat.primeCounting 237446772 = 13029086 :=
  derive 237446772 15409 19840187 6811245 13029086 16384
    eprefix16 (by decide) W854.FixedRough.rough237446772 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237487380 : Nat.primeCounting 237487380 = 13031174 :=
  derive 237487380 15410 19843574 6812544 13031174 16384
    eprefix16 (by decide) W854.FixedRough.rough237487380 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237512508 : Nat.primeCounting 237512508 = 13032484 :=
  derive 237512508 15411 19845684 6813344 13032484 16384
    eprefix16 (by decide) W854.FixedRough.rough237512508 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237529698 : Nat.primeCounting 237529698 = 13033393 :=
  derive 237529698 15411 19847133 6813884 13033393 16384
    eprefix16 (by decide) W854.FixedRough.rough237529698 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237541812 : Nat.primeCounting 237541812 = 13034050 :=
  derive 237541812 15412 19848161 6814255 13034050 16384
    eprefix16 (by decide) W854.FixedRough.rough237541812 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237551172 : Nat.primeCounting 237551172 = 13034543 :=
  derive 237551172 15412 19848938 6814539 13034543 16384
    eprefix16 (by decide) W854.FixedRough.rough237551172 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237557364 : Nat.primeCounting 237557364 = 13034851 :=
  derive 237557364 15412 19849461 6814754 13034851 16384
    eprefix16 (by decide) W854.FixedRough.rough237557364 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237559938 : Nat.primeCounting 237559938 = 13034975 :=
  derive 237559938 15412 19849683 6814852 13034975 16384
    eprefix16 (by decide) W854.FixedRough.rough237559938 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237560442 : Nat.primeCounting 237560442 = 13035000 :=
  derive 237560442 15412 19849722 6814866 13035000 16384
    eprefix16 (by decide) W854.FixedRough.rough237560442 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237560568 : Nat.primeCounting 237560568 = 13035006 :=
  derive 237560568 15412 19849732 6814870 13035006 16384
    eprefix16 (by decide) W854.FixedRough.rough237560568 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237560856 : Nat.primeCounting 237560856 = 13035023 :=
  derive 237560856 15413 19849760 6814881 13035023 16384
    eprefix16 (by decide) W854.FixedRough.rough237560856 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237561234 : Nat.primeCounting 237561234 = 13035050 :=
  derive 237561234 15413 19849795 6814889 13035050 16384
    eprefix16 (by decide) W854.FixedRough.rough237561234 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237562980 : Nat.primeCounting 237562980 = 13035152 :=
  derive 237562980 15413 19849947 6814939 13035152 16384
    eprefix16 (by decide) W854.FixedRough.rough237562980 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237564456 : Nat.primeCounting 237564456 = 13035235 :=
  derive 237564456 15413 19850069 6814978 13035235 16384
    eprefix16 (by decide) W854.FixedRough.rough237564456 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237566472 : Nat.primeCounting 237566472 = 13035363 :=
  derive 237566472 15413 19850250 6815031 13035363 16384
    eprefix16 (by decide) W854.FixedRough.rough237566472 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237568722 : Nat.primeCounting 237568722 = 13035473 :=
  derive 237568722 15413 19850438 6815109 13035473 16384
    eprefix16 (by decide) W854.FixedRough.rough237568722 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237570324 : Nat.primeCounting 237570324 = 13035566 :=
  derive 237570324 15413 19850576 6815154 13035566 16384
    eprefix16 (by decide) W854.FixedRough.rough237570324 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank237571548 : Nat.primeCounting 237571548 = 13035616 :=
  derive 237571548 15413 19850670 6815198 13035616 16384
    eprefix16 (by decide) W854.FixedRough.rough237571548 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank249968470 : Nat.primeCounting 249968470 = 13677714 :=
  derive 249968470 15810 20888890 7211320 13677714 16384
    eprefix16 (by decide) W854.FixedRough.rough249968470 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank264129227 : Nat.primeCounting 264129227 = 14408830 :=
  derive 264129227 16252 22074426 7665740 14408830 16384
    eprefix16 (by decide) W854.FixedRough.rough264129227 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank278020431 : Nat.primeCounting 278020431 = 15124318 :=
  derive 278020431 16673 23237548 8113374 15124318 17408
    eprefix17 (by decide) W854.FixedRough.rough278020431 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank291614703 : Nat.primeCounting 291614703 = 15822332 :=
  derive 291614703 17076 24375395 8553207 15822332 17408
    eprefix17 (by decide) W854.FixedRough.rough291614703 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank304876969 : Nat.primeCounting 304876969 = 16502082 :=
  derive 304876969 17460 25485646 8983708 16502082 18432
    eprefix18 (by decide) W854.FixedRough.rough304876969 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank317792219 : Nat.primeCounting 317792219 = 17162633 :=
  derive 317792219 17826 26566463 9403974 17162633 18432
    eprefix18 (by decide) W854.FixedRough.rough317792219 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank330342688 : Nat.primeCounting 330342688 = 17802763 :=
  derive 330342688 18175 27616541 9813922 17802763 18432
    eprefix18 (by decide) W854.FixedRough.rough330342688 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank342505158 : Nat.primeCounting 342505158 = 18422341 :=
  derive 342505158 18506 28634050 10211853 18422341 19456
    eprefix19 (by decide) W854.FixedRough.rough342505158 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank354277140 : Nat.primeCounting 354277140 = 19020822 :=
  derive 354277140 18822 29618735 10598057 19020822 19456
    eprefix19 (by decide) W854.FixedRough.rough354277140 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank365648279 : Nat.primeCounting 365648279 = 19597848 :=
  derive 365648279 19121 30569831 10972127 19597848 19456
    eprefix19 (by decide) W854.FixedRough.rough365648279 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank376611773 : Nat.primeCounting 376611773 = 20153525 :=
  derive 376611773 19406 31486704 11333323 20153525 19456
    eprefix19 (by decide) W854.FixedRough.rough376611773 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank387169636 : Nat.primeCounting 387169636 = 20688089 :=
  derive 387169636 19676 32369664 11681719 20688089 20480
    eprefix20 (by decide) W854.FixedRough.rough387169636 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank397326352 : Nat.primeCounting 397326352 = 21201147 :=
  derive 397326352 19933 33218780 12017777 21201147 20480
    eprefix20 (by decide) W854.FixedRough.rough397326352 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank407074454 : Nat.primeCounting 407074454 = 21693350 :=
  derive 407074454 20176 34033691 12340485 21693350 20480
    eprefix20 (by decide) W854.FixedRough.rough407074454 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank416426311 : Nat.primeCounting 416426311 = 22164709 :=
  derive 416426311 20406 34815609 12651044 22164709 20480
    eprefix20 (by decide) W854.FixedRough.rough416426311 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank425382132 : Nat.primeCounting 425382132 = 22615749 :=
  derive 425382132 20624 35564220 12948615 22615749 21504
    eprefix21 (by decide) W854.FixedRough.rough425382132 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank433951892 : Nat.primeCounting 433951892 = 23046538 :=
  derive 433951892 20831 36280373 13233979 23046538 21504
    eprefix21 (by decide) W854.FixedRough.rough433951892 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank442136883 : Nat.primeCounting 442136883 = 23458127 :=
  derive 442136883 21027 36964452 13506469 23458127 21504
    eprefix21 (by decide) W854.FixedRough.rough442136883 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank449957074 : Nat.primeCounting 449957074 = 23850869 :=
  derive 449957074 21212 37618001 13767276 23850869 21504
    eprefix21 (by decide) W854.FixedRough.rough449957074 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank457419172 : Nat.primeCounting 457419172 = 24225229 :=
  derive 457419172 21387 38241535 14016450 24225229 21504
    eprefix21 (by decide) W854.FixedRough.rough457419172 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank464532012 : Nat.primeCounting 464532012 = 24581784 :=
  derive 464532012 21553 38835850 14254210 24581784 22528
    eprefix22 (by decide) W854.FixedRough.rough464532012 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank471306557 : Nat.primeCounting 471306557 = 24921257 :=
  derive 471306557 21709 39401841 14480728 24921257 22528
    eprefix22 (by decide) W854.FixedRough.rough471306557 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank477756544 : Nat.primeCounting 477756544 = 25243930 :=
  derive 477756544 21857 39940629 14696843 25243930 22528
    eprefix22 (by decide) W854.FixedRough.rough477756544 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank483887331 : Nat.primeCounting 483887331 = 25550752 :=
  derive 483887331 21997 40452852 14902244 25550752 22528
    eprefix22 (by decide) W854.FixedRough.rough483887331 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank489716949 : Nat.primeCounting 489716949 = 25842137 :=
  derive 489716949 22129 40939800 15097807 25842137 22528
    eprefix22 (by decide) W854.FixedRough.rough489716949 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank495253264 : Nat.primeCounting 495253264 = 26118831 :=
  derive 495253264 22254 41402293 15283606 26118831 22528
    eprefix22 (by decide) W854.FixedRough.rough495253264 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank500510450 : Nat.primeCounting 500510450 = 26381366 :=
  derive 500510450 22372 41841354 15460132 26381366 22528
    eprefix22 (by decide) W854.FixedRough.rough500510450 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank505498615 : Nat.primeCounting 505498615 = 26629804 :=
  derive 505498615 22483 42257830 15628170 26629804 22528
    eprefix22 (by decide) W854.FixedRough.rough505498615 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank510218937 : Nat.primeCounting 510218937 = 26865144 :=
  derive 510218937 22588 42651942 15786942 26865144 23552
    eprefix23 (by decide) W854.FixedRough.rough510218937 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank514690397 : Nat.primeCounting 514690397 = 27087750 :=
  derive 514690397 22686 43025278 15937672 27087750 23552
    eprefix23 (by decide) W854.FixedRough.rough514690397 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank518919911 : Nat.primeCounting 518919911 = 27298778 :=
  derive 518919911 22779 43378602 16079968 27298778 23552
    eprefix23 (by decide) W854.FixedRough.rough518919911 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank522929443 : Nat.primeCounting 522929443 = 27498471 :=
  derive 522929443 22867 43713360 16215033 27498471 23552
    eprefix23 (by decide) W854.FixedRough.rough522929443 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank526723610 : Nat.primeCounting 526723610 = 27687463 :=
  derive 526723610 22950 44030287 16342968 27687463 23552
    eprefix23 (by decide) W854.FixedRough.rough526723610 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank530314458 : Nat.primeCounting 530314458 = 27866422 :=
  derive 530314458 23028 44330152 16463874 27866422 23552
    eprefix23 (by decide) W854.FixedRough.rough530314458 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank533714679 : Nat.primeCounting 533714679 = 28035501 :=
  derive 533714679 23102 44614046 16578689 28035501 23552
    eprefix23 (by decide) W854.FixedRough.rough533714679 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank536927180 : Nat.primeCounting 536927180 = 28195572 :=
  derive 536927180 23171 44882223 16686795 28195572 23552
    eprefix23 (by decide) W854.FixedRough.rough536927180 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank539968529 : Nat.primeCounting 539968529 = 28346839 :=
  derive 539968529 23237 45136117 16789422 28346839 23552
    eprefix23 (by decide) W854.FixedRough.rough539968529 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank542842602 : Nat.primeCounting 542842602 = 28489579 :=
  derive 542842602 23298 45376067 16886632 28489579 23552
    eprefix23 (by decide) W854.FixedRough.rough542842602 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank545554662 : Nat.primeCounting 545554662 = 28624202 :=
  derive 545554662 23357 45602387 16978329 28624202 23552
    eprefix23 (by decide) W854.FixedRough.rough545554662 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank558942442 : Nat.primeCounting 558942442 = 29289789 :=
  derive 558942442 23641 46720129 17430484 29289789 24576
    eprefix24 (by decide) W854.FixedRough.rough558942442 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank568393422 : Nat.primeCounting 568393422 = 29758692 :=
  derive 568393422 23841 47508996 17750448 29758692 24576
    eprefix24 (by decide) W854.FixedRough.rough568393422 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank575012566 : Nat.primeCounting 575012566 = 30086937 :=
  derive 575012566 23979 48061430 17974637 30086937 24576
    eprefix24 (by decide) W854.FixedRough.rough575012566 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank579640092 : Nat.primeCounting 579640092 = 30316350 :=
  derive 579640092 24075 48447575 18131369 30316350 24576
    eprefix24 (by decide) W854.FixedRough.rough579640092 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank582868458 : Nat.primeCounting 582868458 = 30476350 :=
  derive 582868458 24142 48717019 18240813 30476350 24576
    eprefix24 (by decide) W854.FixedRough.rough582868458 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank585127121 : Nat.primeCounting 585127121 = 30588171 :=
  derive 585127121 24189 48905462 18317435 30588171 24576
    eprefix24 (by decide) W854.FixedRough.rough585127121 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank586683221 : Nat.primeCounting 586683221 = 30665262 :=
  derive 586683221 24221 49035293 18370175 30665262 24576
    eprefix24 (by decide) W854.FixedRough.rough586683221 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank587763865 : Nat.primeCounting 587763865 = 30718699 :=
  derive 587763865 24243 49125578 18407023 30718699 24576
    eprefix24 (by decide) W854.FixedRough.rough587763865 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank588505207 : Nat.primeCounting 588505207 = 30755347 :=
  derive 588505207 24259 49187318 18432115 30755347 24576
    eprefix24 (by decide) W854.FixedRough.rough588505207 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank589008973 : Nat.primeCounting 589008973 = 30780275 :=
  derive 589008973 24269 49229400 18449269 30780275 24576
    eprefix24 (by decide) W854.FixedRough.rough589008973 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank589370733 : Nat.primeCounting 589370733 = 30798242 :=
  derive 589370733 24276 49259551 18461453 30798242 24576
    eprefix24 (by decide) W854.FixedRough.rough589370733 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank589625029 : Nat.primeCounting 589625029 = 30810849 :=
  derive 589625029 24282 49280788 18470083 30810849 24576
    eprefix24 (by decide) W854.FixedRough.rough589625029 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank589801406 : Nat.primeCounting 589801406 = 30819603 :=
  derive 589801406 24285 49295471 18476012 30819603 24576
    eprefix24 (by decide) W854.FixedRough.rough589801406 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank589929637 : Nat.primeCounting 589929637 = 30826029 :=
  derive 589929637 24288 49306203 18480318 30826029 24576
    eprefix24 (by decide) W854.FixedRough.rough589929637 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590022737 : Nat.primeCounting 590022737 = 30830676 :=
  derive 590022737 24290 49314002 18483470 30830676 24576
    eprefix24 (by decide) W854.FixedRough.rough590022737 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590088059 : Nat.primeCounting 590088059 = 30833913 :=
  derive 590088059 24291 49319441 18485672 30833913 24576
    eprefix24 (by decide) W854.FixedRough.rough590088059 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590138751 : Nat.primeCounting 590138751 = 30836402 :=
  derive 590138751 24292 49323643 18487385 30836402 24576
    eprefix24 (by decide) W854.FixedRough.rough590138751 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590171127 : Nat.primeCounting 590171127 = 30838010 :=
  derive 590171127 24293 49326319 18488453 30838010 24576
    eprefix24 (by decide) W854.FixedRough.rough590171127 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590190260 : Nat.primeCounting 590190260 = 30838962 :=
  derive 590190260 24293 49327961 18489143 30838962 24576
    eprefix24 (by decide) W854.FixedRough.rough590190260 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590203085 : Nat.primeCounting 590203085 = 30839590 :=
  derive 590203085 24294 49329026 18489580 30839590 24576
    eprefix24 (by decide) W854.FixedRough.rough590203085 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590213383 : Nat.primeCounting 590213383 = 30840115 :=
  derive 590213383 24294 49329869 18489898 30840115 24576
    eprefix24 (by decide) W854.FixedRough.rough590213383 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590220584 : Nat.primeCounting 590220584 = 30840488 :=
  derive 590220584 24294 49330498 18490154 30840488 24576
    eprefix24 (by decide) W854.FixedRough.rough590220584 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590227690 : Nat.primeCounting 590227690 = 30840829 :=
  derive 590227690 24294 49331081 18490396 30840829 24576
    eprefix24 (by decide) W854.FixedRough.rough590227690 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590231642 : Nat.primeCounting 590231642 = 30841018 :=
  derive 590231642 24294 49331412 18490538 30841018 24576
    eprefix24 (by decide) W854.FixedRough.rough590231642 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590233694 : Nat.primeCounting 590233694 = 30841121 :=
  derive 590233694 24294 49331569 18490592 30841121 24576
    eprefix24 (by decide) W854.FixedRough.rough590233694 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590235157 : Nat.primeCounting 590235157 = 30841202 :=
  derive 590235157 24294 49331693 18490635 30841202 24576
    eprefix24 (by decide) W854.FixedRough.rough590235157 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590236715 : Nat.primeCounting 590236715 = 30841279 :=
  derive 590236715 24294 49331823 18490688 30841279 24576
    eprefix24 (by decide) W854.FixedRough.rough590236715 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590237437 : Nat.primeCounting 590237437 = 30841307 :=
  derive 590237437 24294 49331879 18490716 30841307 24576
    eprefix24 (by decide) W854.FixedRough.rough590237437 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590237494 : Nat.primeCounting 590237494 = 30841309 :=
  derive 590237494 24294 49331883 18490718 30841309 24576
    eprefix24 (by decide) W854.FixedRough.rough590237494 (by decide +kernel) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rank590237761 : Nat.primeCounting 590237761 = 30841326 :=
  derive 590237761 24294 49331910 18490728 30841326 24576
    eprefix24 (by decide) W854.FixedRough.rough590237761 (by decide +kernel) (by decide)

def anchors : List (ℕ × ℕ) := [(286166,24931),(685062,55438),(33629361,2067989),(36764144,2248156),(39826983,2423822),(51187403,3068008),(94085016,5439807),(94085731,5439846),(102819660,5914512),(109391712,6270330),(115796436,6615540),(118537034,6763130),(122010216,6949592),(128023152,7272283),(132752131,7525340),(139423848,7881420),(144796056,8167803),(149950950,8441844),(154883688,8703394),(159591588,8952789),(168357858,9416324),(172424328,9631078),(176289900,9834818),(179957220,10028100),(183436296,10210544),(186720288,10383386),(189831444,10546566),(195537822,10845641),(198152034,10982164),(221015415,12175327),(230605566,12674045),(233251278,12811351),(234868542,12895230),(236360598,12972685),(236806008,12995744),(237087762,13010442),(237266592,13019751),(237377904,13025497),(237446772,13029086),(237487380,13031174),(237512508,13032484),(237529698,13033393),(237541812,13034050),(237551172,13034543),(237557364,13034851),(237559938,13034975),(237560442,13035000),(237560568,13035006),(237560856,13035023),(237561234,13035050),(237562980,13035152),(237564456,13035235),(237566472,13035363),(237568722,13035473),(237570324,13035566),(237571548,13035616),(249968470,13677714),(264129227,14408830),(278020431,15124318),(291614703,15822332),(304876969,16502082),(317792219,17162633),(330342688,17802763),(342505158,18422341),(354277140,19020822),(365648279,19597848),(376611773,20153525),(387169636,20688089),(397326352,21201147),(407074454,21693350),(416426311,22164709),(425382132,22615749),(433951892,23046538),(442136883,23458127),(449957074,23850869),(457419172,24225229),(464532012,24581784),(471306557,24921257),(477756544,25243930),(483887331,25550752),(489716949,25842137),(495253264,26118831),(500510450,26381366),(505498615,26629804),(510218937,26865144),(514690397,27087750),(518919911,27298778),(522929443,27498471),(526723610,27687463),(530314458,27866422),(533714679,28035501),(536927180,28195572),(539968529,28346839),(542842602,28489579),(545554662,28624202),(558942442,29289789),(568393422,29758692),(575012566,30086937),(579640092,30316350),(582868458,30476350),(585127121,30588171),(586683221,30665262),(587763865,30718699),(588505207,30755347),(589008973,30780275),(589370733,30798242),(589625029,30810849),(589801406,30819603),(589929637,30826029),(590022737,30830676),(590088059,30833913),(590138751,30836402),(590171127,30838010),(590190260,30838962),(590203085,30839590),(590213383,30840115),(590220584,30840488),(590227690,30840829),(590231642,30841018),(590233694,30841121),(590235157,30841202),(590236715,30841279),(590237437,30841307),(590237494,30841309),(590237761,30841326)]
private def Checked (rs : List (ℕ × ℕ)) : Prop := ∀ row ∈ rs, Nat.primeCounting row.1 = row.2
private theorem prepend (x r : ℕ) {tail : List (ℕ × ℕ)} (h : Nat.primeCounting x = r)
    (t : Checked tail) : Checked ((x,r)::tail) := by
  intro row hr
  obtain rfl | inside := List.mem_cons.mp hr
  · exact h
  · exact t row inside

private theorem empty : Checked [] := by simp [Checked]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem allAnchors : ∀ row ∈ anchors, Nat.primeCounting row.1 = row.2 :=
  prepend 286166 24931 rank286166 (prepend 685062 55438 rank685062 (prepend 33629361 2067989 rank33629361 (prepend 36764144 2248156 rank36764144 (prepend 39826983 2423822 rank39826983 (prepend 51187403 3068008 rank51187403 (prepend 94085016 5439807 rank94085016 (prepend 94085731 5439846 rank94085731 (prepend 102819660 5914512 rank102819660 (prepend 109391712 6270330 rank109391712 (prepend 115796436 6615540 rank115796436 (prepend 118537034 6763130 rank118537034 (prepend 122010216 6949592 rank122010216 (prepend 128023152 7272283 rank128023152 (prepend 132752131 7525340 rank132752131 (prepend 139423848 7881420 rank139423848 (prepend 144796056 8167803 rank144796056 (prepend 149950950 8441844 rank149950950 (prepend 154883688 8703394 rank154883688 (prepend 159591588 8952789 rank159591588 (prepend 168357858 9416324 rank168357858 (prepend 172424328 9631078 rank172424328 (prepend 176289900 9834818 rank176289900 (prepend 179957220 10028100 rank179957220 (prepend 183436296 10210544 rank183436296 (prepend 186720288 10383386 rank186720288 (prepend 189831444 10546566 rank189831444 (prepend 195537822 10845641 rank195537822 (prepend 198152034 10982164 rank198152034 (prepend 221015415 12175327 rank221015415 (prepend 230605566 12674045 rank230605566 (prepend 233251278 12811351 rank233251278 (prepend 234868542 12895230 rank234868542 (prepend 236360598 12972685 rank236360598 (prepend 236806008 12995744 rank236806008 (prepend 237087762 13010442 rank237087762 (prepend 237266592 13019751 rank237266592 (prepend 237377904 13025497 rank237377904 (prepend 237446772 13029086 rank237446772 (prepend 237487380 13031174 rank237487380 (prepend 237512508 13032484 rank237512508 (prepend 237529698 13033393 rank237529698 (prepend 237541812 13034050 rank237541812 (prepend 237551172 13034543 rank237551172 (prepend 237557364 13034851 rank237557364 (prepend 237559938 13034975 rank237559938 (prepend 237560442 13035000 rank237560442 (prepend 237560568 13035006 rank237560568 (prepend 237560856 13035023 rank237560856 (prepend 237561234 13035050 rank237561234 (prepend 237562980 13035152 rank237562980 (prepend 237564456 13035235 rank237564456 (prepend 237566472 13035363 rank237566472 (prepend 237568722 13035473 rank237568722 (prepend 237570324 13035566 rank237570324 (prepend 237571548 13035616 rank237571548 (prepend 249968470 13677714 rank249968470 (prepend 264129227 14408830 rank264129227 (prepend 278020431 15124318 rank278020431 (prepend 291614703 15822332 rank291614703 (prepend 304876969 16502082 rank304876969 (prepend 317792219 17162633 rank317792219 (prepend 330342688 17802763 rank330342688 (prepend 342505158 18422341 rank342505158 (prepend 354277140 19020822 rank354277140 (prepend 365648279 19597848 rank365648279 (prepend 376611773 20153525 rank376611773 (prepend 387169636 20688089 rank387169636 (prepend 397326352 21201147 rank397326352 (prepend 407074454 21693350 rank407074454 (prepend 416426311 22164709 rank416426311 (prepend 425382132 22615749 rank425382132 (prepend 433951892 23046538 rank433951892 (prepend 442136883 23458127 rank442136883 (prepend 449957074 23850869 rank449957074 (prepend 457419172 24225229 rank457419172 (prepend 464532012 24581784 rank464532012 (prepend 471306557 24921257 rank471306557 (prepend 477756544 25243930 rank477756544 (prepend 483887331 25550752 rank483887331 (prepend 489716949 25842137 rank489716949 (prepend 495253264 26118831 rank495253264 (prepend 500510450 26381366 rank500510450 (prepend 505498615 26629804 rank505498615 (prepend 510218937 26865144 rank510218937 (prepend 514690397 27087750 rank514690397 (prepend 518919911 27298778 rank518919911 (prepend 522929443 27498471 rank522929443 (prepend 526723610 27687463 rank526723610 (prepend 530314458 27866422 rank530314458 (prepend 533714679 28035501 rank533714679 (prepend 536927180 28195572 rank536927180 (prepend 539968529 28346839 rank539968529 (prepend 542842602 28489579 rank542842602 (prepend 545554662 28624202 rank545554662 (prepend 558942442 29289789 rank558942442 (prepend 568393422 29758692 rank568393422 (prepend 575012566 30086937 rank575012566 (prepend 579640092 30316350 rank579640092 (prepend 582868458 30476350 rank582868458 (prepend 585127121 30588171 rank585127121 (prepend 586683221 30665262 rank586683221 (prepend 587763865 30718699 rank587763865 (prepend 588505207 30755347 rank588505207 (prepend 589008973 30780275 rank589008973 (prepend 589370733 30798242 rank589370733 (prepend 589625029 30810849 rank589625029 (prepend 589801406 30819603 rank589801406 (prepend 589929637 30826029 rank589929637 (prepend 590022737 30830676 rank590022737 (prepend 590088059 30833913 rank590088059 (prepend 590138751 30836402 rank590138751 (prepend 590171127 30838010 rank590171127 (prepend 590190260 30838962 rank590190260 (prepend 590203085 30839590 rank590203085 (prepend 590213383 30840115 rank590213383 (prepend 590220584 30840488 rank590220584 (prepend 590227690 30840829 rank590227690 (prepend 590231642 30841018 rank590231642 (prepend 590233694 30841121 rank590233694 (prepend 590235157 30841202 rank590235157 (prepend 590236715 30841279 rank590236715 (prepend 590237437 30841307 rank590237437 (prepend 590237494 30841309 rank590237494 (prepend 590237761 30841326 rank590237761 (empty)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end W854.FixedAnchors

#print axioms W854.FixedAnchors.allAnchors
