import W854Original19

/-! W854 uses the original accepted sieve boundaries from stock run 47722870712.
The segmented sieve and popcount are due to @tushargupta-hy. -/

namespace W854.BasinRanks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_449 : List (ℕ × ℕ) := [(8365,12922184),(8374,12922185),(78457,12929505),(78466,12929508),(144355,12936264),(144364,12936266),(205177,12942510),(205186,12942512),(261400,12948364),(261409,12948367)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_449 : PLift (W854.SingleRank18.Checked 117702656 12921333 offsets0_449) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q235422043 : Nat.primeCounting' 235422043 = 12923985 :=
  W854.SingleRank18.point 8365 12922184 W854.SingleRank18.boundary449 checked0_449.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q235422061 : Nat.primeCounting' 235422061 = 12923986 :=
  W854.SingleRank18.point 8374 12922185 W854.SingleRank18.boundary449 checked0_449.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q235562227 : Nat.primeCounting' 235562227 = 12931306 :=
  W854.SingleRank18.point 78457 12929505 W854.SingleRank18.boundary449 checked0_449.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q235562245 : Nat.primeCounting' 235562245 = 12931309 :=
  W854.SingleRank18.point 78466 12929508 W854.SingleRank18.boundary449 checked0_449.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q235694023 : Nat.primeCounting' 235694023 = 12938065 :=
  W854.SingleRank18.point 144355 12936264 W854.SingleRank18.boundary449 checked0_449.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q235694041 : Nat.primeCounting' 235694041 = 12938067 :=
  W854.SingleRank18.point 144364 12936266 W854.SingleRank18.boundary449 checked0_449.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q235815667 : Nat.primeCounting' 235815667 = 12944311 :=
  W854.SingleRank18.point 205177 12942510 W854.SingleRank18.boundary449 checked0_449.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q235815685 : Nat.primeCounting' 235815685 = 12944313 :=
  W854.SingleRank18.point 205186 12942512 W854.SingleRank18.boundary449 checked0_449.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q235928113 : Nat.primeCounting' 235928113 = 12950165 :=
  W854.SingleRank18.point 261400 12948364 W854.SingleRank18.boundary449 checked0_449.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q235928131 : Nat.primeCounting' 235928131 = 12950168 :=
  W854.SingleRank18.point 261409 12948367 W854.SingleRank18.boundary449 checked0_449.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_450 : List (ℕ × ℕ) := [(51951,12953853),(51960,12953857),(101352,12958986),(101361,12958988),(147531,12963837),(147540,12963838),(191190,12968385),(191199,12968387),(232131,12972576),(232140,12972579)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_450 : PLift (W854.SingleRank18.Checked 117964800 12948440 offsets0_450) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q236033503 : Nat.primeCounting' 236033503 = 12955654 :=
  W854.SingleRank18.point 51951 12953853 W854.SingleRank18.boundary450 checked0_450.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q236033521 : Nat.primeCounting' 236033521 = 12955658 :=
  W854.SingleRank18.point 51960 12953857 W854.SingleRank18.boundary450 checked0_450.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q236132305 : Nat.primeCounting' 236132305 = 12960787 :=
  W854.SingleRank18.point 101352 12958986 W854.SingleRank18.boundary450 checked0_450.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q236132323 : Nat.primeCounting' 236132323 = 12960789 :=
  W854.SingleRank18.point 101361 12958988 W854.SingleRank18.boundary450 checked0_450.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q236224663 : Nat.primeCounting' 236224663 = 12965638 :=
  W854.SingleRank18.point 147531 12963837 W854.SingleRank18.boundary450 checked0_450.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q236224681 : Nat.primeCounting' 236224681 = 12965639 :=
  W854.SingleRank18.point 147540 12963838 W854.SingleRank18.boundary450 checked0_450.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q236311981 : Nat.primeCounting' 236311981 = 12970186 :=
  W854.SingleRank18.point 191190 12968385 W854.SingleRank18.boundary450 checked0_450.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q236311999 : Nat.primeCounting' 236311999 = 12970188 :=
  W854.SingleRank18.point 191199 12968387 W854.SingleRank18.boundary450 checked0_450.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q236393863 : Nat.primeCounting' 236393863 = 12974377 :=
  W854.SingleRank18.point 232131 12972576 W854.SingleRank18.boundary450 checked0_450.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q236393881 : Nat.primeCounting' 236393881 = 12974380 :=
  W854.SingleRank18.point 232140 12972579 W854.SingleRank18.boundary450 checked0_450.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_451 : List (ℕ × ℕ) := [(7715,12976481),(7724,12976484),(42851,12980081),(42860,12980082),(75242,12983498),(75251,12983501),(106004,12986718),(106013,12986720),(134975,12989680),(134984,12989681),(161633,12992440),(161642,12992441),(186473,12995064),(186482,12995066),(210089,12997496),(210098,12997497),(231977,12999768),(231986,12999771),(252434,13001956),(252443,13001957)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_451 : PLift (W854.SingleRank18.Checked 118226944 12975657 offsets0_451) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q236469319 : Nat.primeCounting' 236469319 = 12978282 :=
  W854.SingleRank18.point 7715 12976481 W854.SingleRank18.boundary451 checked0_451.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q236469337 : Nat.primeCounting' 236469337 = 12978285 :=
  W854.SingleRank18.point 7724 12976484 W854.SingleRank18.boundary451 checked0_451.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q236539591 : Nat.primeCounting' 236539591 = 12981882 :=
  W854.SingleRank18.point 42851 12980081 W854.SingleRank18.boundary451 checked0_451.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q236539609 : Nat.primeCounting' 236539609 = 12981883 :=
  W854.SingleRank18.point 42860 12980082 W854.SingleRank18.boundary451 checked0_451.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q236604373 : Nat.primeCounting' 236604373 = 12985299 :=
  W854.SingleRank18.point 75242 12983498 W854.SingleRank18.boundary451 checked0_451.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q236604391 : Nat.primeCounting' 236604391 = 12985302 :=
  W854.SingleRank18.point 75251 12983501 W854.SingleRank18.boundary451 checked0_451.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q236665897 : Nat.primeCounting' 236665897 = 12988519 :=
  W854.SingleRank18.point 106004 12986718 W854.SingleRank18.boundary451 checked0_451.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q236665915 : Nat.primeCounting' 236665915 = 12988521 :=
  W854.SingleRank18.point 106013 12986720 W854.SingleRank18.boundary451 checked0_451.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q236723839 : Nat.primeCounting' 236723839 = 12991481 :=
  W854.SingleRank18.point 134975 12989680 W854.SingleRank18.boundary451 checked0_451.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q236723857 : Nat.primeCounting' 236723857 = 12991482 :=
  W854.SingleRank18.point 134984 12989681 W854.SingleRank18.boundary451 checked0_451.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q236777155 : Nat.primeCounting' 236777155 = 12994241 :=
  W854.SingleRank18.point 161633 12992440 W854.SingleRank18.boundary451 checked0_451.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q236777173 : Nat.primeCounting' 236777173 = 12994242 :=
  W854.SingleRank18.point 161642 12992441 W854.SingleRank18.boundary451 checked0_451.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q236826835 : Nat.primeCounting' 236826835 = 12996865 :=
  W854.SingleRank18.point 186473 12995064 W854.SingleRank18.boundary451 checked0_451.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q236826853 : Nat.primeCounting' 236826853 = 12996867 :=
  W854.SingleRank18.point 186482 12995066 W854.SingleRank18.boundary451 checked0_451.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q236874067 : Nat.primeCounting' 236874067 = 12999297 :=
  W854.SingleRank18.point 210089 12997496 W854.SingleRank18.boundary451 checked0_451.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q236874085 : Nat.primeCounting' 236874085 = 12999298 :=
  W854.SingleRank18.point 210098 12997497 W854.SingleRank18.boundary451 checked0_451.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q236917843 : Nat.primeCounting' 236917843 = 13001569 :=
  W854.SingleRank18.point 231977 12999768 W854.SingleRank18.boundary451 checked0_451.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q236917861 : Nat.primeCounting' 236917861 = 13001572 :=
  W854.SingleRank18.point 231986 12999771 W854.SingleRank18.boundary451 checked0_451.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q236958757 : Nat.primeCounting' 236958757 = 13003757 :=
  W854.SingleRank18.point 252434 13001956 W854.SingleRank18.boundary451 checked0_451.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q236958775 : Nat.primeCounting' 236958775 = 13003758 :=
  W854.SingleRank18.point 252443 13001957 W854.SingleRank18.boundary451 checked0_451.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_452 : List (ℕ × ℕ) := [(9973,13003996),(9982,13003999),(28351,13005907),(28360,13005909),(41702,13007308),(41712,13007310),(45541,13007699),(45550,13007701),(61669,13009351),(61678,13009354),(76528,13010890),(76537,13010891),(90379,13012368),(90388,13012370),(103690,13013744),(103699,13013747),(116065,13015014),(116074,13015015),(127495,13016237),(127504,13016240),(138502,13017381),(138511,13017383),(148807,13018440),(148816,13018442),(158338,13019413),(158347,13019414),(167086,13020323),(167095,13020324),(175276,13021165),(175285,13021166),(182854,13021941),(182863,13021943),(189838,13022683),(189847,13022685),(196516,13023384),(196525,13023386),(202825,13024006),(202834,13024009),(208432,13024601),(208441,13024602),(213778,13025164),(213787,13025167),(218854,13025704),(218863,13025706),(223705,13026206),(223714,13026207),(228223,13026666),(228232,13026669),(232363,13027093),(232372,13027094),(236206,13027486),(236215,13027488),(239743,13027838),(239752,13027840),(242920,13028158),(242929,13028159),(245791,13028457),(245800,13028460),(248491,13028756),(248500,13028757),(251173,13029017),(251182,13029018),(253522,13029249),(253531,13029250),(255610,13029481),(255619,13029483),(257698,13029709),(257707,13029711),(259750,13029917),(259759,13029919),(261622,13030107),(261631,13030108)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_452 : PLift (W854.SingleRank18.Checked 118489088 13002980 offsets0_452) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q236998123 : Nat.primeCounting' 236998123 = 13005797 :=
  W854.SingleRank18.point 9973 13003996 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q236998141 : Nat.primeCounting' 236998141 = 13005800 :=
  W854.SingleRank18.point 9982 13003999 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237034879 : Nat.primeCounting' 237034879 = 13007708 :=
  W854.SingleRank18.point 28351 13005907 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237034897 : Nat.primeCounting' 237034897 = 13007710 :=
  W854.SingleRank18.point 28360 13005909 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237061581 : Nat.primeCounting' 237061581 = 13009109 :=
  W854.SingleRank18.point 41702 13007308 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237061600 : Nat.primeCounting' 237061600 = 13009111 :=
  W854.SingleRank18.point 41712 13007310 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237069259 : Nat.primeCounting' 237069259 = 13009500 :=
  W854.SingleRank18.point 45541 13007699 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237069277 : Nat.primeCounting' 237069277 = 13009502 :=
  W854.SingleRank18.point 45550 13007701 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237101515 : Nat.primeCounting' 237101515 = 13011152 :=
  W854.SingleRank18.point 61669 13009351 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237101533 : Nat.primeCounting' 237101533 = 13011155 :=
  W854.SingleRank18.point 61678 13009354 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237131233 : Nat.primeCounting' 237131233 = 13012691 :=
  W854.SingleRank18.point 76528 13010890 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237131251 : Nat.primeCounting' 237131251 = 13012692 :=
  W854.SingleRank18.point 76537 13010891 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237158935 : Nat.primeCounting' 237158935 = 13014169 :=
  W854.SingleRank18.point 90379 13012368 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237158953 : Nat.primeCounting' 237158953 = 13014171 :=
  W854.SingleRank18.point 90388 13012370 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237185557 : Nat.primeCounting' 237185557 = 13015545 :=
  W854.SingleRank18.point 103690 13013744 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237185575 : Nat.primeCounting' 237185575 = 13015548 :=
  W854.SingleRank18.point 103699 13013747 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237210307 : Nat.primeCounting' 237210307 = 13016815 :=
  W854.SingleRank18.point 116065 13015014 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237210325 : Nat.primeCounting' 237210325 = 13016816 :=
  W854.SingleRank18.point 116074 13015015 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237233167 : Nat.primeCounting' 237233167 = 13018038 :=
  W854.SingleRank18.point 127495 13016237 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237233185 : Nat.primeCounting' 237233185 = 13018041 :=
  W854.SingleRank18.point 127504 13016240 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237255181 : Nat.primeCounting' 237255181 = 13019182 :=
  W854.SingleRank18.point 138502 13017381 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237255199 : Nat.primeCounting' 237255199 = 13019184 :=
  W854.SingleRank18.point 138511 13017383 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237275791 : Nat.primeCounting' 237275791 = 13020241 :=
  W854.SingleRank18.point 148807 13018440 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237275809 : Nat.primeCounting' 237275809 = 13020243 :=
  W854.SingleRank18.point 148816 13018442 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237294853 : Nat.primeCounting' 237294853 = 13021214 :=
  W854.SingleRank18.point 158338 13019413 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237294871 : Nat.primeCounting' 237294871 = 13021215 :=
  W854.SingleRank18.point 158347 13019414 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237312349 : Nat.primeCounting' 237312349 = 13022124 :=
  W854.SingleRank18.point 167086 13020323 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237312367 : Nat.primeCounting' 237312367 = 13022125 :=
  W854.SingleRank18.point 167095 13020324 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237328729 : Nat.primeCounting' 237328729 = 13022966 :=
  W854.SingleRank18.point 175276 13021165 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237328747 : Nat.primeCounting' 237328747 = 13022967 :=
  W854.SingleRank18.point 175285 13021166 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237343885 : Nat.primeCounting' 237343885 = 13023742 :=
  W854.SingleRank18.point 182854 13021941 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237343903 : Nat.primeCounting' 237343903 = 13023744 :=
  W854.SingleRank18.point 182863 13021943 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237357853 : Nat.primeCounting' 237357853 = 13024484 :=
  W854.SingleRank18.point 189838 13022683 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237357871 : Nat.primeCounting' 237357871 = 13024486 :=
  W854.SingleRank18.point 189847 13022685 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237371209 : Nat.primeCounting' 237371209 = 13025185 :=
  W854.SingleRank18.point 196516 13023384 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237371227 : Nat.primeCounting' 237371227 = 13025187 :=
  W854.SingleRank18.point 196525 13023386 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237383827 : Nat.primeCounting' 237383827 = 13025807 :=
  W854.SingleRank18.point 202825 13024006 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237383845 : Nat.primeCounting' 237383845 = 13025810 :=
  W854.SingleRank18.point 202834 13024009 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237395041 : Nat.primeCounting' 237395041 = 13026402 :=
  W854.SingleRank18.point 208432 13024601 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237395059 : Nat.primeCounting' 237395059 = 13026403 :=
  W854.SingleRank18.point 208441 13024602 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237405733 : Nat.primeCounting' 237405733 = 13026965 :=
  W854.SingleRank18.point 213778 13025164 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237405751 : Nat.primeCounting' 237405751 = 13026968 :=
  W854.SingleRank18.point 213787 13025167 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237415885 : Nat.primeCounting' 237415885 = 13027505 :=
  W854.SingleRank18.point 218854 13025704 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237415903 : Nat.primeCounting' 237415903 = 13027507 :=
  W854.SingleRank18.point 218863 13025706 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237425587 : Nat.primeCounting' 237425587 = 13028007 :=
  W854.SingleRank18.point 223705 13026206 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237425605 : Nat.primeCounting' 237425605 = 13028008 :=
  W854.SingleRank18.point 223714 13026207 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237434623 : Nat.primeCounting' 237434623 = 13028467 :=
  W854.SingleRank18.point 228223 13026666 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237434641 : Nat.primeCounting' 237434641 = 13028470 :=
  W854.SingleRank18.point 228232 13026669 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237442903 : Nat.primeCounting' 237442903 = 13028894 :=
  W854.SingleRank18.point 232363 13027093 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237442921 : Nat.primeCounting' 237442921 = 13028895 :=
  W854.SingleRank18.point 232372 13027094 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237450589 : Nat.primeCounting' 237450589 = 13029287 :=
  W854.SingleRank18.point 236206 13027486 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237450607 : Nat.primeCounting' 237450607 = 13029289 :=
  W854.SingleRank18.point 236215 13027488 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237457663 : Nat.primeCounting' 237457663 = 13029639 :=
  W854.SingleRank18.point 239743 13027838 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237457681 : Nat.primeCounting' 237457681 = 13029641 :=
  W854.SingleRank18.point 239752 13027840 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237464017 : Nat.primeCounting' 237464017 = 13029959 :=
  W854.SingleRank18.point 242920 13028158 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237464035 : Nat.primeCounting' 237464035 = 13029960 :=
  W854.SingleRank18.point 242929 13028159 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237469759 : Nat.primeCounting' 237469759 = 13030258 :=
  W854.SingleRank18.point 245791 13028457 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237469777 : Nat.primeCounting' 237469777 = 13030261 :=
  W854.SingleRank18.point 245800 13028460 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237475159 : Nat.primeCounting' 237475159 = 13030557 :=
  W854.SingleRank18.point 248491 13028756 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237475177 : Nat.primeCounting' 237475177 = 13030558 :=
  W854.SingleRank18.point 248500 13028757 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237480523 : Nat.primeCounting' 237480523 = 13030818 :=
  W854.SingleRank18.point 251173 13029017 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237480541 : Nat.primeCounting' 237480541 = 13030819 :=
  W854.SingleRank18.point 251182 13029018 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237485221 : Nat.primeCounting' 237485221 = 13031050 :=
  W854.SingleRank18.point 253522 13029249 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237485239 : Nat.primeCounting' 237485239 = 13031051 :=
  W854.SingleRank18.point 253531 13029250 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237489397 : Nat.primeCounting' 237489397 = 13031282 :=
  W854.SingleRank18.point 255610 13029481 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237489415 : Nat.primeCounting' 237489415 = 13031284 :=
  W854.SingleRank18.point 255619 13029483 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237493573 : Nat.primeCounting' 237493573 = 13031510 :=
  W854.SingleRank18.point 257698 13029709 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237493591 : Nat.primeCounting' 237493591 = 13031512 :=
  W854.SingleRank18.point 257707 13029711 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237497677 : Nat.primeCounting' 237497677 = 13031718 :=
  W854.SingleRank18.point 259750 13029917 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237497695 : Nat.primeCounting' 237497695 = 13031720 :=
  W854.SingleRank18.point 259759 13029919 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237501421 : Nat.primeCounting' 237501421 = 13031908 :=
  W854.SingleRank18.point 261622 13030107 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237501439 : Nat.primeCounting' 237501439 = 13031909 :=
  W854.SingleRank18.point 261631 13030108 W854.SingleRank18.boundary452 checked0_452.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_453 : List (ℕ × ℕ) := [(1188,13030292),(1197,13030294),(2853,13030458),(2862,13030460),(4347,13030620),(4356,13030622),(5814,13030770),(5823,13030771),(7155,13030925),(7164,13030926),(8550,13031069),(8559,13031070),(9846,13031212),(9855,13031215),(11151,13031339),(11160,13031341),(12285,13031455),(12294,13031457),(13329,13031566),(13338,13031568),(14319,13031670),(14328,13031671),(15255,13031771),(15264,13031772),(16164,13031867),(16173,13031869),(17028,13031961),(17037,13031964),(17874,13032051),(17883,13032052),(18684,13032139),(18693,13032141),(19476,13032224),(19485,13032225),(20241,13032312),(20250,13032316),(21051,13032394),(21060,13032396),(21771,13032461),(21780,13032464),(22383,13032532),(22392,13032533),(23013,13032597),(23022,13032599),(23607,13032658),(23616,13032659),(24147,13032721),(24156,13032722),(24714,13032778),(24723,13032779),(25227,13032838),(25236,13032841),(25767,13032890),(25776,13032892),(26235,13032941),(26244,13032942),(26694,13032983),(26703,13032984),(27072,13033014),(27081,13033017),(27360,13033039),(27369,13033041),(27576,13033068),(27585,13033070),(27837,13033093),(27846,13033094),(28062,13033108),(28071,13033111),(28206,13033126),(28215,13033127),(28359,13033140),(28368,13033142),(28494,13033152),(28503,13033154),(28593,13033162),(28602,13033163),(28683,13033169),(28692,13033171),(28755,13033175),(28764,13033176),(28800,13033178),(28809,13033179),(28827,13033181),(28836,13033184),(28863,13033186),(28872,13033187),(28899,13033189),(28908,13033190),(28926,13033192),(28935,13033195),(28971,13033197),(28980,13033198),(28998,13033199),(29007,13033200),(29016,13033201),(29025,13033203),(29043,13033204),(29052,13033205),(29061,13033206),(29070,13033208),(29088,13033210),(29097,13033212),(29124,13033213),(29133,13033214),(29142,13033214),(29151,13033216),(29160,13033216),(29169,13033219),(29178,13033221),(29187,13033222),(29214,13033226),(29223,13033228),(29268,13033230),(29277,13033231),(29295,13033232),(29304,13033235),(29322,13033236),(29331,13033239),(29349,13033240),(29358,13033243),(29394,13033251),(29403,13033252),(29484,13033262),(29493,13033263),(29583,13033275),(29592,13033277),(29709,13033283),(29718,13033286),(29790,13033292),(29799,13033293),(29853,13033298),(29862,13033300),(29907,13033306),(29916,13033309),(29988,13033318),(29997,13033320),(30096,13033328),(30105,13033332),(30204,13033344),(30213,13033346),(30321,13033352),(30330,13033354),(30393,13033363),(30402,13033365),(30501,13033381),(30510,13033383),(30663,13033405),(30672,13033406),(30870,13033422),(30879,13033423),(31023,13033437),(31032,13033438),(31158,13033456),(31167,13033458),(31338,13033475),(31347,13033476),(31500,13033493),(31509,13033495),(31671,13033518),(31680,13033520),(31896,13033545),(31905,13033548),(32148,13033576),(32157,13033579),(32409,13033598),(32418,13033601),(32625,13033618),(32634,13033621),(32787,13033635),(32796,13033636),(32940,13033650),(32949,13033652),(33084,13033665),(33093,13033666),(33210,13033679),(33219,13033680),(33336,13033691),(33345,13033694),(33453,13033709),(33462,13033711),(33606,13033724),(33615,13033725),(33741,13033740),(33750,13033742),(33885,13033757),(33894,13033759),(34047,13033775),(34056,13033776),(34200,13033790),(34209,13033791),(34335,13033802),(34344,13033803),(34443,13033808),(34452,13033810),(34497,13033814),(34506,13033815),(34560,13033815)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_453 : PLift (W854.SingleRank18.Checked 118751232 13030161 offsets0_453) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237504841 : Nat.primeCounting' 237504841 = 13032093 :=
  W854.SingleRank18.point 1188 13030292 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237504859 : Nat.primeCounting' 237504859 = 13032095 :=
  W854.SingleRank18.point 1197 13030294 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237508171 : Nat.primeCounting' 237508171 = 13032259 :=
  W854.SingleRank18.point 2853 13030458 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237508189 : Nat.primeCounting' 237508189 = 13032261 :=
  W854.SingleRank18.point 2862 13030460 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237511159 : Nat.primeCounting' 237511159 = 13032421 :=
  W854.SingleRank18.point 4347 13030620 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237511177 : Nat.primeCounting' 237511177 = 13032423 :=
  W854.SingleRank18.point 4356 13030622 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237514093 : Nat.primeCounting' 237514093 = 13032571 :=
  W854.SingleRank18.point 5814 13030770 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237514111 : Nat.primeCounting' 237514111 = 13032572 :=
  W854.SingleRank18.point 5823 13030771 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237516775 : Nat.primeCounting' 237516775 = 13032726 :=
  W854.SingleRank18.point 7155 13030925 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237516793 : Nat.primeCounting' 237516793 = 13032727 :=
  W854.SingleRank18.point 7164 13030926 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237519565 : Nat.primeCounting' 237519565 = 13032870 :=
  W854.SingleRank18.point 8550 13031069 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237519583 : Nat.primeCounting' 237519583 = 13032871 :=
  W854.SingleRank18.point 8559 13031070 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237522157 : Nat.primeCounting' 237522157 = 13033013 :=
  W854.SingleRank18.point 9846 13031212 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237522175 : Nat.primeCounting' 237522175 = 13033016 :=
  W854.SingleRank18.point 9855 13031215 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237524767 : Nat.primeCounting' 237524767 = 13033140 :=
  W854.SingleRank18.point 11151 13031339 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237524785 : Nat.primeCounting' 237524785 = 13033142 :=
  W854.SingleRank18.point 11160 13031341 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237527035 : Nat.primeCounting' 237527035 = 13033256 :=
  W854.SingleRank18.point 12285 13031455 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237527053 : Nat.primeCounting' 237527053 = 13033258 :=
  W854.SingleRank18.point 12294 13031457 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237529123 : Nat.primeCounting' 237529123 = 13033367 :=
  W854.SingleRank18.point 13329 13031566 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237529141 : Nat.primeCounting' 237529141 = 13033369 :=
  W854.SingleRank18.point 13338 13031568 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237531103 : Nat.primeCounting' 237531103 = 13033471 :=
  W854.SingleRank18.point 14319 13031670 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237531121 : Nat.primeCounting' 237531121 = 13033472 :=
  W854.SingleRank18.point 14328 13031671 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237532975 : Nat.primeCounting' 237532975 = 13033572 :=
  W854.SingleRank18.point 15255 13031771 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237532993 : Nat.primeCounting' 237532993 = 13033573 :=
  W854.SingleRank18.point 15264 13031772 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237534793 : Nat.primeCounting' 237534793 = 13033668 :=
  W854.SingleRank18.point 16164 13031867 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237534811 : Nat.primeCounting' 237534811 = 13033670 :=
  W854.SingleRank18.point 16173 13031869 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237536521 : Nat.primeCounting' 237536521 = 13033762 :=
  W854.SingleRank18.point 17028 13031961 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237536539 : Nat.primeCounting' 237536539 = 13033765 :=
  W854.SingleRank18.point 17037 13031964 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237538213 : Nat.primeCounting' 237538213 = 13033852 :=
  W854.SingleRank18.point 17874 13032051 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237538231 : Nat.primeCounting' 237538231 = 13033853 :=
  W854.SingleRank18.point 17883 13032052 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237539833 : Nat.primeCounting' 237539833 = 13033940 :=
  W854.SingleRank18.point 18684 13032139 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237539851 : Nat.primeCounting' 237539851 = 13033942 :=
  W854.SingleRank18.point 18693 13032141 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237541417 : Nat.primeCounting' 237541417 = 13034025 :=
  W854.SingleRank18.point 19476 13032224 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237541435 : Nat.primeCounting' 237541435 = 13034026 :=
  W854.SingleRank18.point 19485 13032225 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237542947 : Nat.primeCounting' 237542947 = 13034113 :=
  W854.SingleRank18.point 20241 13032312 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237542965 : Nat.primeCounting' 237542965 = 13034117 :=
  W854.SingleRank18.point 20250 13032316 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237544567 : Nat.primeCounting' 237544567 = 13034195 :=
  W854.SingleRank18.point 21051 13032394 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237544585 : Nat.primeCounting' 237544585 = 13034197 :=
  W854.SingleRank18.point 21060 13032396 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237546007 : Nat.primeCounting' 237546007 = 13034262 :=
  W854.SingleRank18.point 21771 13032461 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237546025 : Nat.primeCounting' 237546025 = 13034265 :=
  W854.SingleRank18.point 21780 13032464 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237547231 : Nat.primeCounting' 237547231 = 13034333 :=
  W854.SingleRank18.point 22383 13032532 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237547249 : Nat.primeCounting' 237547249 = 13034334 :=
  W854.SingleRank18.point 22392 13032533 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237548491 : Nat.primeCounting' 237548491 = 13034398 :=
  W854.SingleRank18.point 23013 13032597 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237548509 : Nat.primeCounting' 237548509 = 13034400 :=
  W854.SingleRank18.point 23022 13032599 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237549679 : Nat.primeCounting' 237549679 = 13034459 :=
  W854.SingleRank18.point 23607 13032658 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237549697 : Nat.primeCounting' 237549697 = 13034460 :=
  W854.SingleRank18.point 23616 13032659 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237550759 : Nat.primeCounting' 237550759 = 13034522 :=
  W854.SingleRank18.point 24147 13032721 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237550777 : Nat.primeCounting' 237550777 = 13034523 :=
  W854.SingleRank18.point 24156 13032722 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237551893 : Nat.primeCounting' 237551893 = 13034579 :=
  W854.SingleRank18.point 24714 13032778 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237551911 : Nat.primeCounting' 237551911 = 13034580 :=
  W854.SingleRank18.point 24723 13032779 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237552919 : Nat.primeCounting' 237552919 = 13034639 :=
  W854.SingleRank18.point 25227 13032838 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237552937 : Nat.primeCounting' 237552937 = 13034642 :=
  W854.SingleRank18.point 25236 13032841 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237553999 : Nat.primeCounting' 237553999 = 13034691 :=
  W854.SingleRank18.point 25767 13032890 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237554017 : Nat.primeCounting' 237554017 = 13034693 :=
  W854.SingleRank18.point 25776 13032892 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237554935 : Nat.primeCounting' 237554935 = 13034742 :=
  W854.SingleRank18.point 26235 13032941 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237554953 : Nat.primeCounting' 237554953 = 13034743 :=
  W854.SingleRank18.point 26244 13032942 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237555853 : Nat.primeCounting' 237555853 = 13034784 :=
  W854.SingleRank18.point 26694 13032983 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237555871 : Nat.primeCounting' 237555871 = 13034785 :=
  W854.SingleRank18.point 26703 13032984 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237556609 : Nat.primeCounting' 237556609 = 13034815 :=
  W854.SingleRank18.point 27072 13033014 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237556627 : Nat.primeCounting' 237556627 = 13034818 :=
  W854.SingleRank18.point 27081 13033017 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237557185 : Nat.primeCounting' 237557185 = 13034840 :=
  W854.SingleRank18.point 27360 13033039 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237557203 : Nat.primeCounting' 237557203 = 13034842 :=
  W854.SingleRank18.point 27369 13033041 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237557617 : Nat.primeCounting' 237557617 = 13034869 :=
  W854.SingleRank18.point 27576 13033068 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237557635 : Nat.primeCounting' 237557635 = 13034871 :=
  W854.SingleRank18.point 27585 13033070 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237558139 : Nat.primeCounting' 237558139 = 13034894 :=
  W854.SingleRank18.point 27837 13033093 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237558157 : Nat.primeCounting' 237558157 = 13034895 :=
  W854.SingleRank18.point 27846 13033094 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237558589 : Nat.primeCounting' 237558589 = 13034909 :=
  W854.SingleRank18.point 28062 13033108 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237558607 : Nat.primeCounting' 237558607 = 13034912 :=
  W854.SingleRank18.point 28071 13033111 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237558877 : Nat.primeCounting' 237558877 = 13034927 :=
  W854.SingleRank18.point 28206 13033126 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237558895 : Nat.primeCounting' 237558895 = 13034928 :=
  W854.SingleRank18.point 28215 13033127 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237559183 : Nat.primeCounting' 237559183 = 13034941 :=
  W854.SingleRank18.point 28359 13033140 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237559201 : Nat.primeCounting' 237559201 = 13034943 :=
  W854.SingleRank18.point 28368 13033142 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237559453 : Nat.primeCounting' 237559453 = 13034953 :=
  W854.SingleRank18.point 28494 13033152 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237559471 : Nat.primeCounting' 237559471 = 13034955 :=
  W854.SingleRank18.point 28503 13033154 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237559651 : Nat.primeCounting' 237559651 = 13034963 :=
  W854.SingleRank18.point 28593 13033162 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237559669 : Nat.primeCounting' 237559669 = 13034964 :=
  W854.SingleRank18.point 28602 13033163 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237559831 : Nat.primeCounting' 237559831 = 13034970 :=
  W854.SingleRank18.point 28683 13033169 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237559849 : Nat.primeCounting' 237559849 = 13034972 :=
  W854.SingleRank18.point 28692 13033171 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237559975 : Nat.primeCounting' 237559975 = 13034976 :=
  W854.SingleRank18.point 28755 13033175 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237559993 : Nat.primeCounting' 237559993 = 13034977 :=
  W854.SingleRank18.point 28764 13033176 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237560065 : Nat.primeCounting' 237560065 = 13034979 :=
  W854.SingleRank18.point 28800 13033178 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237560083 : Nat.primeCounting' 237560083 = 13034980 :=
  W854.SingleRank18.point 28809 13033179 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237560119 : Nat.primeCounting' 237560119 = 13034982 :=
  W854.SingleRank18.point 28827 13033181 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237560137 : Nat.primeCounting' 237560137 = 13034985 :=
  W854.SingleRank18.point 28836 13033184 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237560191 : Nat.primeCounting' 237560191 = 13034987 :=
  W854.SingleRank18.point 28863 13033186 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237560209 : Nat.primeCounting' 237560209 = 13034988 :=
  W854.SingleRank18.point 28872 13033187 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237560263 : Nat.primeCounting' 237560263 = 13034990 :=
  W854.SingleRank18.point 28899 13033189 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237560281 : Nat.primeCounting' 237560281 = 13034991 :=
  W854.SingleRank18.point 28908 13033190 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237560317 : Nat.primeCounting' 237560317 = 13034993 :=
  W854.SingleRank18.point 28926 13033192 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237560335 : Nat.primeCounting' 237560335 = 13034996 :=
  W854.SingleRank18.point 28935 13033195 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237560407 : Nat.primeCounting' 237560407 = 13034998 :=
  W854.SingleRank18.point 28971 13033197 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237560425 : Nat.primeCounting' 237560425 = 13034999 :=
  W854.SingleRank18.point 28980 13033198 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237560461 : Nat.primeCounting' 237560461 = 13035000 :=
  W854.SingleRank18.point 28998 13033199 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237560479 : Nat.primeCounting' 237560479 = 13035001 :=
  W854.SingleRank18.point 29007 13033200 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237560497 : Nat.primeCounting' 237560497 = 13035002 :=
  W854.SingleRank18.point 29016 13033201 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237560515 : Nat.primeCounting' 237560515 = 13035004 :=
  W854.SingleRank18.point 29025 13033203 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237560551 : Nat.primeCounting' 237560551 = 13035005 :=
  W854.SingleRank18.point 29043 13033204 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237560569 : Nat.primeCounting' 237560569 = 13035006 :=
  W854.SingleRank18.point 29052 13033205 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237560587 : Nat.primeCounting' 237560587 = 13035007 :=
  W854.SingleRank18.point 29061 13033206 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237560605 : Nat.primeCounting' 237560605 = 13035009 :=
  W854.SingleRank18.point 29070 13033208 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237560641 : Nat.primeCounting' 237560641 = 13035011 :=
  W854.SingleRank18.point 29088 13033210 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237560659 : Nat.primeCounting' 237560659 = 13035013 :=
  W854.SingleRank18.point 29097 13033212 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237560713 : Nat.primeCounting' 237560713 = 13035014 :=
  W854.SingleRank18.point 29124 13033213 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237560731 : Nat.primeCounting' 237560731 = 13035015 :=
  W854.SingleRank18.point 29133 13033214 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237560749 : Nat.primeCounting' 237560749 = 13035015 :=
  W854.SingleRank18.point 29142 13033214 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237560767 : Nat.primeCounting' 237560767 = 13035017 :=
  W854.SingleRank18.point 29151 13033216 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237560785 : Nat.primeCounting' 237560785 = 13035017 :=
  W854.SingleRank18.point 29160 13033216 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237560803 : Nat.primeCounting' 237560803 = 13035020 :=
  W854.SingleRank18.point 29169 13033219 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237560821 : Nat.primeCounting' 237560821 = 13035022 :=
  W854.SingleRank18.point 29178 13033221 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237560839 : Nat.primeCounting' 237560839 = 13035023 :=
  W854.SingleRank18.point 29187 13033222 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237560893 : Nat.primeCounting' 237560893 = 13035027 :=
  W854.SingleRank18.point 29214 13033226 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237560911 : Nat.primeCounting' 237560911 = 13035029 :=
  W854.SingleRank18.point 29223 13033228 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237561001 : Nat.primeCounting' 237561001 = 13035031 :=
  W854.SingleRank18.point 29268 13033230 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237561019 : Nat.primeCounting' 237561019 = 13035032 :=
  W854.SingleRank18.point 29277 13033231 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237561055 : Nat.primeCounting' 237561055 = 13035033 :=
  W854.SingleRank18.point 29295 13033232 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237561073 : Nat.primeCounting' 237561073 = 13035036 :=
  W854.SingleRank18.point 29304 13033235 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237561109 : Nat.primeCounting' 237561109 = 13035037 :=
  W854.SingleRank18.point 29322 13033236 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237561127 : Nat.primeCounting' 237561127 = 13035040 :=
  W854.SingleRank18.point 29331 13033239 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237561163 : Nat.primeCounting' 237561163 = 13035041 :=
  W854.SingleRank18.point 29349 13033240 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237561181 : Nat.primeCounting' 237561181 = 13035044 :=
  W854.SingleRank18.point 29358 13033243 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237561253 : Nat.primeCounting' 237561253 = 13035052 :=
  W854.SingleRank18.point 29394 13033251 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237561271 : Nat.primeCounting' 237561271 = 13035053 :=
  W854.SingleRank18.point 29403 13033252 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237561433 : Nat.primeCounting' 237561433 = 13035063 :=
  W854.SingleRank18.point 29484 13033262 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237561451 : Nat.primeCounting' 237561451 = 13035064 :=
  W854.SingleRank18.point 29493 13033263 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237561631 : Nat.primeCounting' 237561631 = 13035076 :=
  W854.SingleRank18.point 29583 13033275 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237561649 : Nat.primeCounting' 237561649 = 13035078 :=
  W854.SingleRank18.point 29592 13033277 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237561883 : Nat.primeCounting' 237561883 = 13035084 :=
  W854.SingleRank18.point 29709 13033283 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237561901 : Nat.primeCounting' 237561901 = 13035087 :=
  W854.SingleRank18.point 29718 13033286 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237562045 : Nat.primeCounting' 237562045 = 13035093 :=
  W854.SingleRank18.point 29790 13033292 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237562063 : Nat.primeCounting' 237562063 = 13035094 :=
  W854.SingleRank18.point 29799 13033293 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237562171 : Nat.primeCounting' 237562171 = 13035099 :=
  W854.SingleRank18.point 29853 13033298 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237562189 : Nat.primeCounting' 237562189 = 13035101 :=
  W854.SingleRank18.point 29862 13033300 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237562279 : Nat.primeCounting' 237562279 = 13035107 :=
  W854.SingleRank18.point 29907 13033306 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237562297 : Nat.primeCounting' 237562297 = 13035110 :=
  W854.SingleRank18.point 29916 13033309 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237562441 : Nat.primeCounting' 237562441 = 13035119 :=
  W854.SingleRank18.point 29988 13033318 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237562459 : Nat.primeCounting' 237562459 = 13035121 :=
  W854.SingleRank18.point 29997 13033320 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237562657 : Nat.primeCounting' 237562657 = 13035129 :=
  W854.SingleRank18.point 30096 13033328 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237562675 : Nat.primeCounting' 237562675 = 13035133 :=
  W854.SingleRank18.point 30105 13033332 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237562873 : Nat.primeCounting' 237562873 = 13035145 :=
  W854.SingleRank18.point 30204 13033344 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237562891 : Nat.primeCounting' 237562891 = 13035147 :=
  W854.SingleRank18.point 30213 13033346 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237563107 : Nat.primeCounting' 237563107 = 13035153 :=
  W854.SingleRank18.point 30321 13033352 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237563125 : Nat.primeCounting' 237563125 = 13035155 :=
  W854.SingleRank18.point 30330 13033354 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237563251 : Nat.primeCounting' 237563251 = 13035164 :=
  W854.SingleRank18.point 30393 13033363 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237563269 : Nat.primeCounting' 237563269 = 13035166 :=
  W854.SingleRank18.point 30402 13033365 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237563467 : Nat.primeCounting' 237563467 = 13035182 :=
  W854.SingleRank18.point 30501 13033381 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237563485 : Nat.primeCounting' 237563485 = 13035184 :=
  W854.SingleRank18.point 30510 13033383 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237563791 : Nat.primeCounting' 237563791 = 13035206 :=
  W854.SingleRank18.point 30663 13033405 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237563809 : Nat.primeCounting' 237563809 = 13035207 :=
  W854.SingleRank18.point 30672 13033406 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237564205 : Nat.primeCounting' 237564205 = 13035223 :=
  W854.SingleRank18.point 30870 13033422 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237564223 : Nat.primeCounting' 237564223 = 13035224 :=
  W854.SingleRank18.point 30879 13033423 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237564511 : Nat.primeCounting' 237564511 = 13035238 :=
  W854.SingleRank18.point 31023 13033437 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237564529 : Nat.primeCounting' 237564529 = 13035239 :=
  W854.SingleRank18.point 31032 13033438 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237564781 : Nat.primeCounting' 237564781 = 13035257 :=
  W854.SingleRank18.point 31158 13033456 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237564799 : Nat.primeCounting' 237564799 = 13035259 :=
  W854.SingleRank18.point 31167 13033458 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237565141 : Nat.primeCounting' 237565141 = 13035276 :=
  W854.SingleRank18.point 31338 13033475 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237565159 : Nat.primeCounting' 237565159 = 13035277 :=
  W854.SingleRank18.point 31347 13033476 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237565465 : Nat.primeCounting' 237565465 = 13035294 :=
  W854.SingleRank18.point 31500 13033493 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237565483 : Nat.primeCounting' 237565483 = 13035296 :=
  W854.SingleRank18.point 31509 13033495 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237565807 : Nat.primeCounting' 237565807 = 13035319 :=
  W854.SingleRank18.point 31671 13033518 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237565825 : Nat.primeCounting' 237565825 = 13035321 :=
  W854.SingleRank18.point 31680 13033520 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237566257 : Nat.primeCounting' 237566257 = 13035346 :=
  W854.SingleRank18.point 31896 13033545 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237566275 : Nat.primeCounting' 237566275 = 13035349 :=
  W854.SingleRank18.point 31905 13033548 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237566761 : Nat.primeCounting' 237566761 = 13035377 :=
  W854.SingleRank18.point 32148 13033576 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237566779 : Nat.primeCounting' 237566779 = 13035380 :=
  W854.SingleRank18.point 32157 13033579 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237567283 : Nat.primeCounting' 237567283 = 13035399 :=
  W854.SingleRank18.point 32409 13033598 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237567301 : Nat.primeCounting' 237567301 = 13035402 :=
  W854.SingleRank18.point 32418 13033601 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237567715 : Nat.primeCounting' 237567715 = 13035419 :=
  W854.SingleRank18.point 32625 13033618 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237567733 : Nat.primeCounting' 237567733 = 13035422 :=
  W854.SingleRank18.point 32634 13033621 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237568039 : Nat.primeCounting' 237568039 = 13035436 :=
  W854.SingleRank18.point 32787 13033635 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237568057 : Nat.primeCounting' 237568057 = 13035437 :=
  W854.SingleRank18.point 32796 13033636 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237568345 : Nat.primeCounting' 237568345 = 13035451 :=
  W854.SingleRank18.point 32940 13033650 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237568363 : Nat.primeCounting' 237568363 = 13035453 :=
  W854.SingleRank18.point 32949 13033652 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237568633 : Nat.primeCounting' 237568633 = 13035466 :=
  W854.SingleRank18.point 33084 13033665 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237568651 : Nat.primeCounting' 237568651 = 13035467 :=
  W854.SingleRank18.point 33093 13033666 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237568885 : Nat.primeCounting' 237568885 = 13035480 :=
  W854.SingleRank18.point 33210 13033679 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237568903 : Nat.primeCounting' 237568903 = 13035481 :=
  W854.SingleRank18.point 33219 13033680 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237569137 : Nat.primeCounting' 237569137 = 13035492 :=
  W854.SingleRank18.point 33336 13033691 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237569155 : Nat.primeCounting' 237569155 = 13035495 :=
  W854.SingleRank18.point 33345 13033694 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237569371 : Nat.primeCounting' 237569371 = 13035510 :=
  W854.SingleRank18.point 33453 13033709 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237569389 : Nat.primeCounting' 237569389 = 13035512 :=
  W854.SingleRank18.point 33462 13033711 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237569677 : Nat.primeCounting' 237569677 = 13035525 :=
  W854.SingleRank18.point 33606 13033724 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237569695 : Nat.primeCounting' 237569695 = 13035526 :=
  W854.SingleRank18.point 33615 13033725 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237569947 : Nat.primeCounting' 237569947 = 13035541 :=
  W854.SingleRank18.point 33741 13033740 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237569965 : Nat.primeCounting' 237569965 = 13035543 :=
  W854.SingleRank18.point 33750 13033742 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237570235 : Nat.primeCounting' 237570235 = 13035558 :=
  W854.SingleRank18.point 33885 13033757 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237570253 : Nat.primeCounting' 237570253 = 13035560 :=
  W854.SingleRank18.point 33894 13033759 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237570559 : Nat.primeCounting' 237570559 = 13035576 :=
  W854.SingleRank18.point 34047 13033775 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237570577 : Nat.primeCounting' 237570577 = 13035577 :=
  W854.SingleRank18.point 34056 13033776 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237570865 : Nat.primeCounting' 237570865 = 13035591 :=
  W854.SingleRank18.point 34200 13033790 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237570883 : Nat.primeCounting' 237570883 = 13035592 :=
  W854.SingleRank18.point 34209 13033791 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237571135 : Nat.primeCounting' 237571135 = 13035603 :=
  W854.SingleRank18.point 34335 13033802 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237571153 : Nat.primeCounting' 237571153 = 13035604 :=
  W854.SingleRank18.point 34344 13033803 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237571351 : Nat.primeCounting' 237571351 = 13035609 :=
  W854.SingleRank18.point 34443 13033808 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237571369 : Nat.primeCounting' 237571369 = 13035611 :=
  W854.SingleRank18.point 34452 13033810 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237571459 : Nat.primeCounting' 237571459 = 13035615 :=
  W854.SingleRank18.point 34497 13033814 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237571477 : Nat.primeCounting' 237571477 = 13035616 :=
  W854.SingleRank18.point 34506 13033815 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q237571585 : Nat.primeCounting' 237571585 = 13035616 :=
  W854.SingleRank18.point 34560 13033815 W854.SingleRank18.boundary453 checked0_453.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_25 : List (ℕ × ℕ) := [(145900,13750413),(145909,13750415)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_25 : PLift (W854.LastRank19.Checked 125566976 13735305 offsets1_25) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q251425752 : Nat.primeCounting' 251425752 = 13753112 :=
  W854.LastRank19.point 145900 13750413 W854.LastRank19.boundary25 checked1_25.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q251425771 : Nat.primeCounting' 251425771 = 13753114 :=
  W854.LastRank19.point 145909 13750415 W854.LastRank19.boundary25 checked1_25.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_52 : List (ℕ × ℕ) := [(136031,14480264),(136040,14480265)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_52 : PLift (W854.LastRank19.Checked 132644864 14466055 offsets1_52) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q265561790 : Nat.primeCounting' 265561790 = 14482963 :=
  W854.LastRank19.point 136031 14480264 W854.LastRank19.boundary52 checked1_52.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q265561809 : Nat.primeCounting' 265561809 = 14482964 :=
  W854.LastRank19.point 136040 14480265 W854.LastRank19.boundary52 checked1_52.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_78 : List (ℕ × ℕ) := [(253871,15193944),(253881,15193946)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_78 : PLift (W854.LastRank19.Checked 139460608 15167796 offsets1_78) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q279428959 : Nat.primeCounting' 279428959 = 15196643 :=
  W854.LastRank19.point 253871 15193944 W854.LastRank19.boundary78 checked1_78.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q279428978 : Nat.primeCounting' 279428978 = 15196645 :=
  W854.LastRank19.point 253881 15193946 W854.LastRank19.boundary78 checked1_78.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_104 : List (ℕ × ℕ) := [(218097,15890223),(218106,15890224)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_104 : PLift (W854.LastRank19.Checked 146276352 15867920 offsets1_104) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q292988898 : Nat.primeCounting' 292988898 = 15892922 :=
  W854.LastRank19.point 218097 15890223 W854.LastRank19.boundary104 checked1_104.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q292988917 : Nat.primeCounting' 292988917 = 15892923 :=
  W854.LastRank19.point 218106 15890224 W854.LastRank19.boundary104 checked1_104.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_130 : List (ℕ × ℕ) := [(16994,16568079),(17003,16568081)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_130 : PLift (W854.LastRank19.Checked 153092096 16566346 offsets1_130) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q306218180 : Nat.primeCounting' 306218180 = 16570778 :=
  W854.LastRank19.point 16994 16568079 W854.LastRank19.boundary130 checked1_130.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q306218199 : Nat.primeCounting' 306218199 = 16570780 :=
  W854.LastRank19.point 17003 16568081 W854.LastRank19.boundary130 checked1_130.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_154 : List (ℕ × ℕ) := [(165179,17226435),(165189,17226437)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_154 : PLift (W854.LastRank19.Checked 159383552 17209665 offsets1_154) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q319097463 : Nat.primeCounting' 319097463 = 17229134 :=
  W854.LastRank19.point 165179 17226435 W854.LastRank19.boundary154 checked1_154.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q319097482 : Nat.primeCounting' 319097482 = 17229136 :=
  W854.LastRank19.point 165189 17226437 W854.LastRank19.boundary154 checked1_154.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_178 : List (ℕ × ℕ) := [(128105,17864471),(128115,17864473)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_178 : PLift (W854.LastRank19.Checked 165675008 17851423 offsets1_178) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q331606227 : Nat.primeCounting' 331606227 = 17867170 :=
  W854.LastRank19.point 128105 17864471 W854.LastRank19.boundary178 checked1_178.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q331606246 : Nat.primeCounting' 331606246 = 17867172 :=
  W854.LastRank19.point 128115 17864473 W854.LastRank19.boundary178 checked1_178.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_201 : List (ℕ × ℕ) := [(160135,18481878),(160145,18481879)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_201 : PLift (W854.LastRank19.Checked 171704320 18465508 offsets1_201) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q343728911 : Nat.primeCounting' 343728911 = 18484577 :=
  W854.LastRank19.point 160135 18481878 W854.LastRank19.boundary201 checked1_201.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q343728930 : Nat.primeCounting' 343728930 = 18484578 :=
  W854.LastRank19.point 160145 18481879 W854.LastRank19.boundary201 checked1_201.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_223 : List (ℕ × ℕ) := [(258324,19078216),(258334,19078217)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_223 : PLift (W854.LastRank19.Checked 177471488 19051906 offsets1_223) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q355459625 : Nat.primeCounting' 355459625 = 19080915 :=
  W854.LastRank19.point 258324 19078216 W854.LastRank19.boundary223 checked1_223.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q355459644 : Nat.primeCounting' 355459644 = 19080916 :=
  W854.LastRank19.point 258334 19078217 W854.LastRank19.boundary223 checked1_223.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_245 : List (ℕ × ℕ) := [(156367,19653103),(156377,19653105)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_245 : PLift (W854.LastRank19.Checked 183238656 19637224 offsets1_245) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q366790047 : Nat.primeCounting' 366790047 = 19655802 :=
  W854.LastRank19.point 156367 19653103 W854.LastRank19.boundary245 checked1_245.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q366790066 : Nat.primeCounting' 366790066 = 19655804 :=
  W854.LastRank19.point 156377 19653105 W854.LastRank19.boundary245 checked1_245.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_266 : List (ℕ × ℕ) := [(112770,20206671),(112779,20206673)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_266 : PLift (W854.LastRank19.Checked 188743680 20195204 offsets1_266) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q377712900 : Nat.primeCounting' 377712900 = 20209370 :=
  W854.LastRank19.point 112770 20206671 W854.LastRank19.boundary266 checked1_266.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q377712919 : Nat.primeCounting' 377712919 = 20209372 :=
  W854.LastRank19.point 112779 20206673 W854.LastRank19.boundary266 checked1_266.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_286 : List (ℕ × ℕ) := [(128786,20739128),(128795,20739130)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_286 : PLift (W854.LastRank19.Checked 193986560 20726104 offsets1_286) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q388230692 : Nat.primeCounting' 388230692 = 20741827 :=
  W854.LastRank19.point 128786 20739128 W854.LastRank19.boundary286 checked1_286.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q388230711 : Nat.primeCounting' 388230711 = 20741829 :=
  W854.LastRank19.point 128795 20739130 W854.LastRank19.boundary286 checked1_286.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_305 : List (ℕ × ℕ) := [(206391,21250116),(206401,21250118)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_305 : PLift (W854.LastRank19.Checked 198967296 21229275 offsets1_305) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q398347375 : Nat.primeCounting' 398347375 = 21252815 :=
  W854.LastRank19.point 206391 21250116 W854.LastRank19.boundary305 checked1_305.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q398347394 : Nat.primeCounting' 398347394 = 21252817 :=
  W854.LastRank19.point 206401 21250118 W854.LastRank19.boundary305 checked1_305.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_324 : List (ℕ × ℕ) := [(80051,21740154),(80060,21740155)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_324 : PLift (W854.LastRank19.Checked 203948032 21732019 offsets1_324) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q408056166 : Nat.primeCounting' 408056166 = 21742853 :=
  W854.LastRank19.point 80051 21740154 W854.LastRank19.boundary324 checked1_324.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q408056185 : Nat.primeCounting' 408056185 = 21742854 :=
  W854.LastRank19.point 80060 21740155 W854.LastRank19.boundary324 checked1_324.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_342 : List (ℕ × ℕ) := [(16810,22209516),(16820,22209518)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_342 : PLift (W854.LastRank19.Checked 208666624 22207802 offsets1_342) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q417366869 : Nat.primeCounting' 417366869 = 22212215 :=
  W854.LastRank19.point 16810 22209516 W854.LastRank19.boundary342 checked1_342.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q417366888 : Nat.primeCounting' 417366888 = 22212217 :=
  W854.LastRank19.point 16820 22209518 W854.LastRank19.boundary342 checked1_342.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_359 : List (ℕ × ℕ) := [(19311,22658532),(19320,22658534)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_359 : PLift (W854.LastRank19.Checked 213123072 22656631 offsets1_359) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q426284766 : Nat.primeCounting' 426284766 = 22661231 :=
  W854.LastRank19.point 19311 22658532 W854.LastRank19.boundary359 checked1_359.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q426284785 : Nat.primeCounting' 426284785 = 22661233 :=
  W854.LastRank19.point 19320 22658534 W854.LastRank19.boundary359 checked1_359.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_375 : List (ℕ × ℕ) := [(90649,23087450),(90659,23087451)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_375 : PLift (W854.LastRank19.Checked 217317376 23078404 offsets1_375) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q434816051 : Nat.primeCounting' 434816051 = 23090149 :=
  W854.LastRank19.point 90649 23087450 W854.LastRank19.boundary375 checked1_375.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q434816070 : Nat.primeCounting' 434816070 = 23090150 :=
  W854.LastRank19.point 90659 23087451 W854.LastRank19.boundary375 checked1_375.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_390 : List (ℕ × ℕ) := [(233210,23497215),(233220,23497219)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_390 : PLift (W854.LastRank19.Checked 221249536 23473616 offsets1_390) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q442965493 : Nat.primeCounting' 442965493 = 23499914 :=
  W854.LastRank19.point 233210 23497215 W854.LastRank19.boundary390 checked1_390.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q442965512 : Nat.primeCounting' 442965512 = 23499918 :=
  W854.LastRank19.point 233220 23497219 W854.LastRank19.boundary390 checked1_390.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_405 : List (ℕ × ℕ) := [(193846,23887922),(193856,23887923)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_405 : PLift (W854.LastRank19.Checked 225181696 23868430 offsets1_405) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q450751085 : Nat.primeCounting' 450751085 = 23890621 :=
  W854.LastRank19.point 193846 23887922 W854.LastRank19.boundary405 checked1_405.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q450751104 : Nat.primeCounting' 450751104 = 23890622 :=
  W854.LastRank19.point 193856 23887923 W854.LastRank19.boundary405 checked1_405.down

end W854.BasinRanks

#print axioms W854.BasinRanks.q450751104
