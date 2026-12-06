import WideRanks

/-! Shared survivor counts for the 125 upper-rank trajectory anchors.
The 141 physical sieves use the segment evaluation of @tushargupta-hy.
Each gap between consecutive certified offsets is at most 524286. -/

namespace W854.FixedRough
open H2Masks H2SegT ForwardRanks854.Wide

private def smallPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829]

private theorem valid : PrimeList (839-1) smallPrimes := by
  have enumerate : (List.range 839).filter (fun p => decide p.Prime) = smallPrimes := by decide +kernel
  rw [← enumerate]
  constructor
  · exact List.nodup_range.filter _
  · intro p
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨lt, hp⟩
      exact ⟨hp, by omega⟩
    · rintro ⟨hp, le⟩
      exact ⟨by omega, hp⟩

private abbrev Good (a : ℕ) (rs : List (ℕ × ℕ)) : Prop :=
  ∀ q ∈ rs, Fc 839 (a+q.1) = q.2

private theorem checkBlock (a s c : ℕ) (rs : List (ℕ × ℕ))
    (start : Fc 839 a = c)
    (checked : verify (segTab a s smallPrimes) s 0 c rs = true) : Good a rs :=
  verify_correct (A := a) (S := s) (k := 839) (Y := 839) (o := 0) (c := c) valid (by decide : 3 ≤ 839) (Or.inl rfl) rs start checked

private theorem zero : Fc 839 0 = 0 := by simp [Fc]

private def r0 : List (ℕ × ℕ) := [(143083,24787),(342531,55294),(524286,82662),(1048572,164123),(1572858,247313),(2097144,331516)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h0 : Good 0 r0 :=
  checkBlock 0 2097144 0 r0 zero (by decide +kernel)

private def r1 : List (ℕ × ℕ) := [(524286,416329),(1048572,501515),(1572858,587106),(2097144,672887)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h1 : Good 2097144 r1 :=
  checkBlock 2097144 2097144 331516 r1 (h0 (2097144,331516) (by decide)) (by decide +kernel)

private def r2 : List (ℕ × ℕ) := [(524286,758975),(1048572,845105),(1572858,931489),(2097144,1017988)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h2 : Good 4194288 r2 :=
  checkBlock 4194288 2097144 672887 r2 (h1 (2097144,672887) (by decide)) (by decide +kernel)

private def r3 : List (ℕ × ℕ) := [(524286,1104557),(1048572,1191238),(1572858,1278051),(2097144,1364866)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h3 : Good 6291432 r3 :=
  checkBlock 6291432 2097144 1017988 r3 (h2 (2097144,1017988) (by decide)) (by decide +kernel)

private def r4 : List (ℕ × ℕ) := [(524286,1451843),(1048572,1538815),(1572858,1625843),(2097144,1712908)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h4 : Good 8388576 r4 :=
  checkBlock 8388576 2097144 1364866 r4 (h3 (2097144,1364866) (by decide)) (by decide +kernel)

private def r5 : List (ℕ × ℕ) := [(524286,1800119),(1048572,1887285),(1572858,1974482),(2097144,2061763)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h5 : Good 10485720 r5 :=
  checkBlock 10485720 2097144 1712908 r5 (h4 (2097144,1712908) (by decide)) (by decide +kernel)

private def r6 : List (ℕ × ℕ) := [(524286,2149012),(1048572,2236331),(1572858,2323716),(2097144,2411119)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h6 : Good 12582864 r6 :=
  checkBlock 12582864 2097144 2061763 r6 (h5 (2097144,2061763) (by decide)) (by decide +kernel)

private def r7 : List (ℕ × ℕ) := [(524286,2498586),(1048572,2585999),(1572858,2673456),(2097144,2760928)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h7 : Good 14680008 r7 :=
  checkBlock 14680008 2097144 2411119 r7 (h6 (2097144,2411119) (by decide)) (by decide +kernel)

private def r8 : List (ℕ × ℕ) := [(37529,2767187),(524286,2848330),(1048572,2935827),(1572858,3023370),(1604920,3028719),(2097144,3110961)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h8 : Good 16777152 r8 :=
  checkBlock 16777152 2097144 2760928 r8 (h7 (2097144,2760928) (by decide)) (by decide +kernel)

private def r9 : List (ℕ × ℕ) := [(524286,3198575),(1039196,3284645),(1048572,3286216),(1572858,3373792),(2097144,3461362)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h9 : Good 18874296 r9 :=
  checkBlock 18874296 2097144 3110961 r9 (h8 (2097144,3110961) (by decide)) (by decide +kernel)

private def r10 : List (ℕ × ℕ) := [(524286,3548945),(1048572,3636547),(1572858,3724234),(2097144,3811967)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h10 : Good 20971440 r10 :=
  checkBlock 20971440 2097144 3461362 r10 (h9 (2097144,3461362) (by decide)) (by decide +kernel)

private def r11 : List (ℕ × ℕ) := [(524286,3899600),(1048572,3987193),(1572858,4074883),(2097144,4162679)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h11 : Good 23068584 r11 :=
  checkBlock 23068584 2097144 3811967 r11 (h10 (2097144,3811967) (by decide)) (by decide +kernel)

private def r12 : List (ℕ × ℕ) := [(427974,4234298),(524286,4250421),(1048572,4338156),(1572858,4425864),(2097144,4513536)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h12 : Good 25165728 r12 :=
  checkBlock 25165728 2097144 4162679 r12 (h11 (2097144,4162679) (by decide)) (by decide +kernel)

private def r13 : List (ℕ × ℕ) := [(524286,4601230),(1048572,4689048),(1572858,4776842),(2097144,4864583)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h13 : Good 27262872 r13 :=
  checkBlock 27262872 2097144 4513536 r13 (h12 (2097144,4513536) (by decide)) (by decide +kernel)

private def r14 : List (ℕ × ℕ) := [(524286,4952256),(1048572,5040041),(1572858,5127811),(2097144,5215591)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h14 : Good 29360016 r14 :=
  checkBlock 29360016 2097144 4864583 r14 (h13 (2097144,4864583) (by decide)) (by decide +kernel)

private def r15 : List (ℕ × ℕ) := [(524286,5303438),(1048572,5391143),(1572858,5478962),(2097144,5566819)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h15 : Good 31457160 r15 :=
  checkBlock 31457160 2097144 5215591 r15 (h14 (2097144,5215591) (by decide)) (by decide +kernel)

private def r16 : List (ℕ × ℕ) := [(524286,5654615),(1048572,5742424),(1572858,5830273),(2097144,5918088)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h16 : Good 33554304 r16 :=
  checkBlock 33554304 2097144 5566819 r16 (h15 (2097144,5566819) (by decide)) (by decide +kernel)

private def r17 : List (ℕ × ℕ) := [(524286,6005967),(1048572,6093802),(1572858,6181577),(2097144,6269431)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h17 : Good 35651448 r17 :=
  checkBlock 35651448 2097144 5918088 r17 (h16 (2097144,5918088) (by decide)) (by decide +kernel)

private def r18 : List (ℕ × ℕ) := [(524286,6357220),(1048572,6445057),(1572858,6532841),(2097144,6620700)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h18 : Good 37748592 r18 :=
  checkBlock 37748592 2097144 6269431 r18 (h17 (2097144,6269431) (by decide)) (by decide +kernel)

private def r19 : List (ℕ × ℕ) := [(524286,6708497),(1048572,6796459),(1572858,6884346),(2097144,6972192)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h19 : Good 39845736 r19 :=
  checkBlock 39845736 2097144 6620700 r19 (h18 (2097144,6620700) (by decide)) (by decide +kernel)

private def r20 : List (ℕ × ℕ) := [(524286,7059998),(1048572,7147857),(1572858,7235751),(2097144,7323613)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h20 : Good 41942880 r20 :=
  checkBlock 41942880 2097144 6972192 r20 (h19 (2097144,6972192) (by decide)) (by decide +kernel)

private def r21 : List (ℕ × ℕ) := [(524286,7411414),(1048572,7499254),(1572858,7587195),(2097144,7674992)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h21 : Good 44040024 r21 :=
  checkBlock 44040024 2097144 7323613 r21 (h20 (2097144,7323613) (by decide)) (by decide +kernel)

private def r22 : List (ℕ × ℕ) := [(524286,7762859),(905340,7826718),(905698,7826776),(1048572,7850719),(1572858,7938631),(2097144,8026512)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h22 : Good 46137168 r22 :=
  checkBlock 46137168 2097144 7674992 r22 (h21 (2097144,7674992) (by decide)) (by decide +kernel)

private def r23 : List (ℕ × ℕ) := [(524286,8114420),(1048572,8202293),(1572858,8290082),(2097144,8377945)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h23 : Good 48234312 r23 :=
  checkBlock 48234312 2097144 8026512 r23 (h22 (2097144,8026512) (by decide)) (by decide +kernel)

private def r24 : List (ℕ × ℕ) := [(524286,8465803),(1048572,8553792),(1078374,8558756),(1572858,8641616),(2097144,8729523)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h24 : Good 50331456 r24 :=
  checkBlock 50331456 2097144 8377945 r24 (h23 (2097144,8377945) (by decide)) (by decide +kernel)

private def r25 : List (ℕ × ℕ) := [(524286,8817412),(1048572,8905285),(1572858,8993199),(2097144,9081185)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h25 : Good 52428600 r25 :=
  checkBlock 52428600 2097144 8729523 r25 (h24 (2097144,8729523) (by decide)) (by decide +kernel)

private def r26 : List (ℕ × ℕ) := [(170112,9109653),(524286,9169095),(1048572,9256917),(1572858,9344865),(2097144,9432636)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h26 : Good 54525744 r26 :=
  checkBlock 54525744 2097144 9081185 r26 (h25 (2097144,9081185) (by decide)) (by decide +kernel)

private def r27 : List (ℕ × ℕ) := [(524286,9520525),(1048572,9608342),(1275330,9646344),(1572858,9696293),(2097144,9784138)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h27 : Good 56622888 r27 :=
  checkBlock 56622888 2097144 9432636 r27 (h26 (2097144,9432636) (by decide)) (by decide +kernel)

private def r28 : List (ℕ × ℕ) := [(524286,9872053),(548485,9876112),(1048572,9959891),(1572858,10047797),(2097144,10135707)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h28 : Good 58720032 r28 :=
  checkBlock 58720032 2097144 9784138 r28 (h27 (2097144,9784138) (by decide)) (by decide +kernel)

private def r29 : List (ℕ × ℕ) := [(187932,10167203),(524286,10223486),(1048572,10311429),(1572858,10399332),(2097144,10487252)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h29 : Good 60817176 r29 :=
  checkBlock 60817176 2097144 10135707 r29 (h28 (2097144,10135707) (by decide)) (by decide +kernel)

private def r30 : List (ℕ × ℕ) := [(524286,10575114),(1048572,10663021),(1097256,10671197),(1572858,10751038),(2097144,10838890)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h30 : Good 62914320 r30 :=
  checkBlock 62914320 2097144 10487252 r30 (h29 (2097144,10487252) (by decide)) (by decide +kernel)

private def r31 : List (ℕ × ℕ) := [(524286,10926837),(1048572,11014685),(1364602,11067674),(1572858,11102643),(2097144,11190476)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h31 : Good 65011464 r31 :=
  checkBlock 65011464 2097144 10838890 r31 (h30 (2097144,10838890) (by decide)) (by decide +kernel)

private def r32 : List (ℕ × ℕ) := [(524286,11278402),(1048572,11366171),(1572858,11454146),(2097144,11541952)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h32 : Good 67108608 r32 :=
  checkBlock 67108608 2097144 11190476 r32 (h31 (2097144,11190476) (by decide)) (by decide +kernel)

private def r33 : List (ℕ × ℕ) := [(506172,11626831),(524286,11629864),(1048572,11717721),(1572858,11805570),(2097144,11893578)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h33 : Good 69205752 r33 :=
  checkBlock 69205752 2097144 11541952 r33 (h32 (2097144,11541952) (by decide)) (by decide +kernel)

private def r34 : List (ℕ × ℕ) := [(524286,11981470),(1048572,12069435),(1095132,12077246),(1572858,12157230),(2097144,12245162)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h34 : Good 71302896 r34 :=
  checkBlock 71302896 2097144 11893578 r34 (h33 (2097144,11893578) (by decide)) (by decide +kernel)

private def r35 : List (ℕ × ℕ) := [(524286,12332972),(1048572,12420876),(1572858,12508692),(1575435,12509144),(2097144,12596574)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h35 : Good 73400040 r35 :=
  checkBlock 73400040 2097144 12245162 r35 (h34 (2097144,12245162) (by decide)) (by decide +kernel)

private def r36 : List (ℕ × ℕ) := [(524286,12684420),(1048572,12772336),(1572858,12860182),(1944660,12922497),(2097144,12948113)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h36 : Good 75497184 r36 :=
  checkBlock 75497184 2097144 12596574 r36 (h35 (2097144,12596574) (by decide)) (by decide +kernel)

private def r37 : List (ℕ × ℕ) := [(524286,13035971),(1048572,13123833),(1572858,13211771),(2097144,13299571)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h37 : Good 77594328 r37 :=
  checkBlock 77594328 2097144 12948113 r37 (h36 (2097144,12948113) (by decide)) (by decide +kernel)

private def r38 : List (ℕ × ℕ) := [(104322,13317051),(524286,13387428),(1048572,13475344),(1572858,13563195),(2097144,13651141)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h38 : Good 79691472 r38 :=
  checkBlock 79691472 2097144 13299571 r38 (h37 (2097144,13299571) (by decide)) (by decide +kernel)

private def r39 : List (ℕ × ℕ) := [(524286,13739025),(1048572,13826774),(1572858,13914773),(2097144,14002618)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h39 : Good 81788616 r39 :=
  checkBlock 81788616 2097144 13651141 r39 (h38 (2097144,13651141) (by decide)) (by decide +kernel)

private def r40 : List (ℕ × ℕ) := [(293169,14051771),(524286,14090488),(1048572,14178447),(1572858,14266302),(2097144,14354227)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h40 : Good 83885760 r40 :=
  checkBlock 83885760 2097144 14002618 r40 (h39 (2097144,14002618) (by decide)) (by decide +kernel)

private def r41 : List (ℕ × ℕ) := [(229260,14392646),(524286,14442069),(1048572,14530011),(1572858,14617794),(2097144,14705742)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h41 : Good 85982904 r41 :=
  checkBlock 85982904 2097144 14354227 r41 (h40 (2097144,14354227) (by decide)) (by decide +kernel)

private def r42 : List (ℕ × ℕ) := [(64902,14716612),(524286,14793635),(1048572,14881608),(1572858,14969393),(1898562,15024085),(2097144,15057373)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h42 : Good 88080048 r42 :=
  checkBlock 88080048 2097144 14705742 r42 (h41 (2097144,14705742) (by decide)) (by decide +kernel)

private def r43 : List (ℕ × ℕ) := [(524286,15145125),(1048572,15232957),(1540956,15315360),(1572858,15320707),(2097144,15408650)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h43 : Good 90177192 r43 :=
  checkBlock 90177192 2097144 15057373 r43 (h42 (2097144,15057373) (by decide)) (by decide +kernel)

private def r44 : List (ℕ × ℕ) := [(524286,15496606),(1048572,15584423),(1085808,15590672),(1572858,15672287),(2097144,15760074)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h44 : Good 92274336 r44 :=
  checkBlock 92274336 2097144 15408650 r44 (h43 (2097144,15408650) (by decide)) (by decide +kernel)

private def r45 : List (ℕ × ℕ) := [(524286,15847997),(544242,15851337),(1048572,15935860),(1572858,16023611),(2097144,16111504)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h45 : Good 94371480 r45 :=
  checkBlock 94371480 2097144 15760074 r45 (h44 (2097144,15760074) (by decide)) (by decide +kernel)

private def r46 : List (ℕ × ℕ) := [(524286,16199481),(1048572,16287360),(1300287,16329566),(1572858,16375201),(2097144,16463069)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h46 : Good 96468624 r46 :=
  checkBlock 96468624 2097144 16111504 r46 (h45 (2097144,16111504) (by decide)) (by decide +kernel)

private def r47 : List (ℕ × ℕ) := [(510249,16548441),(524286,16550792),(1048572,16638657),(1572858,16726530),(2097144,16814357)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h47 : Good 98565768 r47 :=
  checkBlock 98565768 2097144 16463069 r47 (h46 (2097144,16463069) (by decide)) (by decide +kernel)

private def r48 : List (ℕ × ℕ) := [(524286,16902178),(1048572,16990120),(1572858,17077921),(2097144,17165734)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h48 : Good 100662912 r48 :=
  checkBlock 100662912 2097144 16814357 r48 (h47 (2097144,16814357) (by decide)) (by decide +kernel)

private def r49 : List (ℕ × ℕ) := [(524286,17253515),(1048572,17341373),(1572858,17429236),(2097144,17517151)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h49 : Good 102760056 r49 :=
  checkBlock 102760056 2097144 17165734 r49 (h48 (2097144,17165734) (by decide)) (by decide +kernel)

private def r50 : List (ℕ × ℕ) := [(524286,17604931),(1048572,17692811),(1572858,17780635),(2097144,17868424)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h50 : Good 104857200 r50 :=
  checkBlock 104857200 2097144 17517151 r50 (h49 (2097144,17517151) (by decide)) (by decide +kernel)

private def r51 : List (ℕ × ℕ) := [(524286,17956374),(1048572,18044155),(1572858,18131943),(2097144,18219843)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h51 : Good 106954344 r51 :=
  checkBlock 106954344 2097144 17868424 r51 (h50 (2097144,17868424) (by decide)) (by decide +kernel)

private def r52 : List (ℕ × ℕ) := [(524286,18307703),(1048572,18395462),(1456220,18463765),(1572858,18483316),(2097144,18571198)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h52 : Good 109051488 r52 :=
  checkBlock 109051488 2097144 18219843 r52 (h51 (2097144,18219843) (by decide)) (by decide +kernel)

private def r53 : List (ℕ × ℕ) := [(524286,18659027),(1048572,18746880),(1572858,18834646),(2097144,18922539)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h53 : Good 111148632 r53 :=
  checkBlock 111148632 2097144 18571198 r53 (h52 (2097144,18571198) (by decide)) (by decide +kernel)

private def r54 : List (ℕ × ℕ) := [(524286,19010388),(1048572,19098159),(1572858,19185975),(2057007,19267125),(2097144,19273885)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h54 : Good 113245776 r54 :=
  checkBlock 113245776 2097144 18922539 r54 (h53 (2097144,18922539) (by decide)) (by decide +kernel)

private def r55 : List (ℕ × ℕ) := [(524286,19361696),(1048572,19449511),(1282719,19488734),(1572858,19537271),(2091351,19624170),(2097144,19625142)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h55 : Good 115342920 r55 :=
  checkBlock 115342920 2097144 19273885 r55 (h54 (2097144,19273885) (by decide)) (by decide +kernel)

private def r56 : List (ℕ × ℕ) := [(524286,19712903),(740235,19749158),(962940,19786437),(1048572,19800818),(1103817,19810072),(1193232,19825061),(1248888,19834425),(1283322,19840187),(1303626,19843574),(1316190,19845684),(1324785,19847133),(1330842,19848161),(1335522,19848938),(1338618,19849461),(1339905,19849683),(1340157,19849722),(1340220,19849732),(1340364,19849760),(1340553,19849795),(1341426,19849947),(1342164,19850069),(1343172,19850250),(1344297,19850438),(1345098,19850576),(1345710,19850670),(1572858,19888735),(2097144,19976559)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h56 : Good 117440064 r56 :=
  checkBlock 117440064 2097144 19625142 r56 (h55 (2097144,19625142) (by decide)) (by decide +kernel)

private def r57 : List (ℕ × ℕ) := [(524286,20064347),(1048572,20152243),(1572858,20240028),(2097144,20327814)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h57 : Good 119537208 r57 :=
  checkBlock 119537208 2097144 19976559 r57 (h56 (2097144,19976559) (by decide)) (by decide +kernel)

private def r58 : List (ℕ × ℕ) := [(524286,20415645),(1048572,20503489),(1572858,20591214),(2097144,20679017)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h58 : Good 121634352 r58 :=
  checkBlock 121634352 2097144 20327814 r58 (h57 (2097144,20327814) (by decide)) (by decide +kernel)

private def r59 : List (ℕ × ℕ) := [(524286,20766792),(1048572,20854695),(1252739,20888890),(1572858,20942506),(2097144,21030310)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h59 : Good 123731496 r59 :=
  checkBlock 123731496 2097144 20679017 r59 (h58 (2097144,20679017) (by decide)) (by decide +kernel)

private def r60 : List (ℕ × ℕ) := [(524286,21118064),(1048572,21205826),(1572858,21293630),(2097144,21381459)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h60 : Good 125828640 r60 :=
  checkBlock 125828640 2097144 21030310 r60 (h59 (2097144,21030310) (by decide)) (by decide +kernel)

private def r61 : List (ℕ × ℕ) := [(524286,21469239),(1048572,21557056),(1572858,21644840),(2097144,21732604)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h61 : Good 127925784 r61 :=
  checkBlock 127925784 2097144 21381459 r61 (h60 (2097144,21381459) (by decide)) (by decide +kernel)

private def r62 : List (ℕ × ℕ) := [(524286,21820357),(1048572,21908230),(1572858,21996070),(2041686,22074426),(2097144,22083708)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h62 : Good 130022928 r62 :=
  checkBlock 130022928 2097144 21732604 r62 (h61 (2097144,21732604) (by decide)) (by decide +kernel)

private def r63 : List (ℕ × ℕ) := [(524286,22171548),(1048572,22259393),(1572858,22347042),(2097144,22434871)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h63 : Good 132120072 r63 :=
  checkBlock 132120072 2097144 22083708 r63 (h62 (2097144,22083708) (by decide)) (by decide +kernel)

private def r64 : List (ℕ × ℕ) := [(524286,22522693),(1048572,22610427),(1572858,22698162),(2097144,22786043)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h64 : Good 134217216 r64 :=
  checkBlock 134217216 2097144 22434871 r64 (h63 (2097144,22434871) (by decide)) (by decide +kernel)

private def r65 : List (ℕ × ℕ) := [(524286,22873749),(1048572,22961699),(1572858,23049474),(2097144,23137313)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h65 : Good 136314360 r65 :=
  checkBlock 136314360 2097144 22786043 r65 (h64 (2097144,22786043) (by decide)) (by decide +kernel)

private def r66 : List (ℕ × ℕ) := [(524286,23225147),(598712,23237548),(1048572,23312832),(1572858,23400683),(2097144,23488450)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h66 : Good 138411504 r66 :=
  checkBlock 138411504 2097144 23137313 r66 (h65 (2097144,23137313) (by decide)) (by decide +kernel)

private def r67 : List (ℕ × ℕ) := [(524286,23576213),(1048572,23664007),(1572858,23751794),(2097144,23839463)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h67 : Good 140508648 r67 :=
  checkBlock 140508648 2097144 23488450 r67 (h66 (2097144,23488450) (by decide)) (by decide +kernel)

private def r68 : List (ℕ × ℕ) := [(524286,23927224),(1048572,24015025),(1572858,24102784),(2097144,24190569)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h68 : Good 142605792 r68 :=
  checkBlock 142605792 2097144 23839463 r68 (h67 (2097144,23839463) (by decide)) (by decide +kernel)

private def r69 : List (ℕ × ℕ) := [(524286,24278300),(1048572,24366050),(1104416,24375395),(1572858,24453853),(2097144,24541596)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h69 : Good 144702936 r69 :=
  checkBlock 144702936 2097144 24190569 r69 (h68 (2097144,24190569) (by decide)) (by decide +kernel)

private def r70 : List (ℕ × ℕ) := [(524286,24629518),(1048572,24717278),(1572858,24805036),(2097144,24892755)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h70 : Good 146800080 r70 :=
  checkBlock 146800080 2097144 24541596 r70 (h69 (2097144,24541596) (by decide)) (by decide +kernel)

private def r71 : List (ℕ × ℕ) := [(524286,24980568),(1048572,25068366),(1572858,25156188),(2097144,25243951)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h71 : Good 148897224 r71 :=
  checkBlock 148897224 2097144 24892755 r71 (h70 (2097144,24892755) (by decide)) (by decide +kernel)

private def r72 : List (ℕ × ℕ) := [(524286,25331567),(1048572,25419387),(1444117,25485646),(1572858,25507171),(2097144,25594902)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h72 : Good 150994368 r72 :=
  checkBlock 150994368 2097144 25243951 r72 (h71 (2097144,25243951) (by decide)) (by decide +kernel)

private def r73 : List (ℕ × ℕ) := [(524286,25682681),(1048572,25770405),(1572858,25858217),(2097144,25946014)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h73 : Good 153091512 r73 :=
  checkBlock 153091512 2097144 25594902 r73 (h72 (2097144,25594902) (by decide)) (by decide +kernel)

private def r74 : List (ℕ × ℕ) := [(524286,26033796),(1048572,26121477),(1572858,26209264),(2097144,26297049)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h74 : Good 155188656 r74 :=
  checkBlock 155188656 2097144 25946014 r74 (h73 (2097144,25946014) (by decide)) (by decide +kernel)

private def r75 : List (ℕ × ℕ) := [(524286,26384757),(1048572,26472463),(1572858,26560184),(1610310,26566463),(2097144,26647871)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h75 : Good 157285800 r75 :=
  checkBlock 157285800 2097144 26297049 r75 (h74 (2097144,26297049) (by decide)) (by decide +kernel)

private def r76 : List (ℕ × ℕ) := [(524286,26735619),(1048572,26823373),(1572858,26911050),(2097144,26998826)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h76 : Good 159382944 r76 :=
  checkBlock 159382944 2097144 26647871 r76 (h75 (2097144,26647871) (by decide)) (by decide +kernel)

private def r77 : List (ℕ × ℕ) := [(524286,27086529),(1048572,27174336),(1572858,27262059),(2097144,27349792)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h77 : Good 161480088 r77 :=
  checkBlock 161480088 2097144 26998826 r77 (h76 (2097144,26998826) (by decide)) (by decide +kernel)

private def r78 : List (ℕ × ℕ) := [(524286,27437555),(1048572,27525253),(1572858,27612987),(1594112,27616541),(2097144,27700722)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h78 : Good 163577232 r78 :=
  checkBlock 163577232 2097144 27349792 r78 (h77 (2097144,27349792) (by decide)) (by decide +kernel)

private def r79 : List (ℕ × ℕ) := [(524286,27788391),(1048572,27876188),(1572858,27963871),(2097144,28051712)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h79 : Good 165674376 r79 :=
  checkBlock 165674376 2097144 27700722 r79 (h78 (2097144,27700722) (by decide)) (by decide +kernel)

private def r80 : List (ℕ × ℕ) := [(524286,28139390),(1048572,28227081),(1572858,28314741),(2097144,28402475)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h80 : Good 167771520 r80 :=
  checkBlock 167771520 2097144 28051712 r80 (h79 (2097144,28051712) (by decide)) (by decide +kernel)

private def r81 : List (ℕ × ℕ) := [(524286,28490254),(1048572,28577999),(1383915,28634050),(1572858,28665688),(2097144,28753374)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h81 : Good 169868664 r81 :=
  checkBlock 169868664 2097144 28402475 r81 (h80 (2097144,28402475) (by decide)) (by decide +kernel)

private def r82 : List (ℕ × ℕ) := [(524286,28841155),(1048572,28928820),(1572858,29016566),(2097144,29104225)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h82 : Good 171965808 r82 :=
  checkBlock 171965808 2097144 28753374 r82 (h81 (2097144,28753374) (by decide)) (by decide +kernel)

private def r83 : List (ℕ × ℕ) := [(524286,29191892),(1048572,29279691),(1572858,29367423),(2097144,29454993)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h83 : Good 174062952 r83 :=
  checkBlock 174062952 2097144 29104225 r83 (h82 (2097144,29104225) (by decide)) (by decide +kernel)

private def r84 : List (ℕ × ℕ) := [(524286,29542779),(978474,29618735),(1048572,29630414),(1572858,29718226),(2097144,29805911)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h84 : Good 176160096 r84 :=
  checkBlock 176160096 2097144 29454993 r84 (h83 (2097144,29454993) (by decide)) (by decide +kernel)

private def r85 : List (ℕ × ℕ) := [(524286,29893528),(1048572,29981235),(1572858,30068975),(2097144,30156523)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h85 : Good 178257240 r85 :=
  checkBlock 178257240 2097144 29805911 r85 (h84 (2097144,29805911) (by decide)) (by decide +kernel)

private def r86 : List (ℕ × ℕ) := [(524286,30244366),(1048572,30332024),(1572858,30419733),(2097144,30507327)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h86 : Good 180354384 r86 :=
  checkBlock 180354384 2097144 30156523 r86 (h85 (2097144,30156523) (by decide)) (by decide +kernel)

private def r87 : List (ℕ × ℕ) := [(372612,30569831),(524286,30595174),(1048572,30682894),(1572858,30770570),(2097144,30858244)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h87 : Good 182451528 r87 :=
  checkBlock 182451528 2097144 30507327 r87 (h86 (2097144,30507327) (by decide)) (by decide +kernel)

private def r88 : List (ℕ × ℕ) := [(524286,30945974),(1048572,31033585),(1572858,31121289),(2097144,31209014)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h88 : Good 184548672 r88 :=
  checkBlock 184548672 2097144 30858244 r88 (h87 (2097144,30858244) (by decide)) (by decide +kernel)

private def r89 : List (ℕ × ℕ) := [(524286,31296718),(1048572,31384455),(1572858,31472146),(1660071,31486704),(2097144,31559879)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h89 : Good 186645816 r89 :=
  checkBlock 186645816 2097144 31209014 r89 (h88 (2097144,31209014) (by decide)) (by decide +kernel)

private def r90 : List (ℕ × ℕ) := [(524286,31647629),(1048572,31735274),(1572858,31823121),(2097144,31910782)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h90 : Good 188742960 r90 :=
  checkBlock 188742960 2097144 31559879 r90 (h89 (2097144,31559879) (by decide)) (by decide +kernel)

private def r91 : List (ℕ × ℕ) := [(524286,31998417),(1048572,32086129),(1572858,32173813),(2097144,32261346)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h91 : Good 190840104 r91 :=
  checkBlock 190840104 2097144 31910782 r91 (h90 (2097144,31910782) (by decide)) (by decide +kernel)

private def r92 : List (ℕ × ℕ) := [(524286,32349028),(647570,32369664),(1048572,32436761),(1572858,32524410),(2097144,32612090)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h92 : Good 192937248 r92 :=
  checkBlock 192937248 2097144 32261346 r92 (h91 (2097144,32261346) (by decide)) (by decide +kernel)

private def r93 : List (ℕ × ℕ) := [(524286,32699710),(1048572,32787409),(1572858,32875082),(2097144,32962761)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h93 : Good 195034392 r93 :=
  checkBlock 195034392 2097144 32612090 r93 (h92 (2097144,32612090) (by decide)) (by decide +kernel)

private def r94 : List (ℕ × ℕ) := [(524286,33050366),(1048572,33138028),(1531640,33218780),(1572858,33225657),(2097144,33313401)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h94 : Good 197131536 r94 :=
  checkBlock 197131536 2097144 32962761 r94 (h93 (2097144,32962761) (by decide)) (by decide +kernel)

private def r95 : List (ℕ × ℕ) := [(524286,33400996),(1048572,33488676),(1572858,33576390),(2097144,33664062)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h95 : Good 199228680 r95 :=
  checkBlock 199228680 2097144 33313401 r95 (h94 (2097144,33313401) (by decide)) (by decide +kernel)

private def r96 : List (ℕ × ℕ) := [(524286,33751716),(1048572,33839376),(1572858,33927016),(2097144,34014580)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h96 : Good 201325824 r96 :=
  checkBlock 201325824 2097144 33664062 r96 (h95 (2097144,33664062) (by decide)) (by decide +kernel)

private def r97 : List (ℕ × ℕ) := [(114259,34033691),(524286,34102255),(1048572,34189890),(1572858,34277594),(2097144,34365282)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h97 : Good 203422968 r97 :=
  checkBlock 203422968 2097144 34014580 r97 (h96 (2097144,34014580) (by decide)) (by decide +kernel)

private def r98 : List (ℕ × ℕ) := [(524286,34452952),(1048572,34540684),(1572858,34628310),(2097144,34715997)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h98 : Good 205520112 r98 :=
  checkBlock 205520112 2097144 34365282 r98 (h97 (2097144,34365282) (by decide)) (by decide +kernel)

private def r99 : List (ℕ × ℕ) := [(524286,34803633),(595900,34815609),(1048572,34891265),(1572858,34978904),(2097144,35066514)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h99 : Good 207617256 r99 :=
  checkBlock 207617256 2097144 34715997 r99 (h98 (2097144,34715997) (by decide)) (by decide +kernel)

private def r100 : List (ℕ × ℕ) := [(524286,35154113),(1048572,35241832),(1572858,35329502),(2097144,35417147)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h100 : Good 209714400 r100 :=
  checkBlock 209714400 2097144 35066514 r100 (h99 (2097144,35066514) (by decide)) (by decide +kernel)

private def r101 : List (ℕ × ℕ) := [(524286,35504868),(879522,35564220),(1048572,35592491),(1572858,35680094),(2097144,35767694)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h101 : Good 211811544 r101 :=
  checkBlock 211811544 2097144 35417147 r101 (h100 (2097144,35417147) (by decide)) (by decide +kernel)

private def r102 : List (ℕ × ℕ) := [(524286,35855346),(1048572,35942931),(1572858,36030673),(2097144,36118262)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h102 : Good 213908688 r102 :=
  checkBlock 213908688 2097144 35767694 r102 (h101 (2097144,35767694) (by decide)) (by decide +kernel)

private def r103 : List (ℕ × ℕ) := [(524286,36205935),(970114,36280373),(1048572,36293477),(1572858,36381072),(2097144,36468758)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h103 : Good 216005832 r103 :=
  checkBlock 216005832 2097144 36118262 r103 (h102 (2097144,36118262) (by decide)) (by decide +kernel)

private def r104 : List (ℕ × ℕ) := [(524286,36556440),(1048572,36644044),(1572858,36731673),(2097144,36819249)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h104 : Good 218102976 r104 :=
  checkBlock 218102976 2097144 36468758 r104 (h103 (2097144,36468758) (by decide)) (by decide +kernel)

private def r105 : List (ℕ × ℕ) := [(524286,36906955),(868322,36964452),(1048572,36994621),(1572858,37082297),(2097144,37169971)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h105 : Good 220200120 r105 :=
  checkBlock 220200120 2097144 36819249 r105 (h104 (2097144,36819249) (by decide)) (by decide +kernel)

private def r106 : List (ℕ × ℕ) := [(524286,37257483),(1048572,37345111),(1572858,37432737),(2097144,37520358)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h106 : Good 222297264 r106 :=
  checkBlock 222297264 2097144 37169971 r106 (h105 (2097144,37169971) (by decide)) (by decide +kernel)

private def r107 : List (ℕ × ℕ) := [(524286,37607996),(584129,37618001),(1048572,37695551),(1572858,37783199),(2097144,37870797)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h107 : Good 224394408 r107 :=
  checkBlock 224394408 2097144 37520358 r107 (h106 (2097144,37520358) (by decide)) (by decide +kernel)

private def r108 : List (ℕ × ℕ) := [(524286,37958433),(1048572,38046056),(1572858,38133687),(2097144,38221395)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h108 : Good 226491552 r108 :=
  checkBlock 226491552 2097144 37870797 r108 (h107 (2097144,37870797) (by decide)) (by decide +kernel)

private def r109 : List (ℕ × ℕ) := [(120890,38241535),(524286,38309036),(1048572,38396616),(1572858,38484255),(2097144,38571841)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h109 : Good 228588696 r109 :=
  checkBlock 228588696 2097144 38221395 r109 (h108 (2097144,38221395) (by decide)) (by decide +kernel)

private def r110 : List (ℕ × ℕ) := [(524286,38659378),(1048572,38747042),(1572858,38834632),(1580166,38835850),(2097144,38922210)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h110 : Good 230685840 r110 :=
  checkBlock 230685840 2097144 38571841 r110 (h109 (2097144,38571841) (by decide)) (by decide +kernel)

private def r111 : List (ℕ × ℕ) := [(524286,39009872),(1048572,39097502),(1572858,39185142),(2097144,39272680)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h111 : Good 232782984 r111 :=
  checkBlock 232782984 2097144 38922210 r111 (h110 (2097144,38922210) (by decide)) (by decide +kernel)

private def r112 : List (ℕ × ℕ) := [(524286,39360236),(773151,39401841),(1048572,39447850),(1572858,39535435),(2097144,39623055)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h112 : Good 234880128 r112 :=
  checkBlock 234880128 2097144 39272680 r112 (h111 (2097144,39272680) (by decide)) (by decide +kernel)

private def r113 : List (ℕ × ℕ) := [(524286,39710611),(1048572,39798109),(1572858,39885735),(1901000,39940629),(2097144,39973446)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h113 : Good 236977272 r113 :=
  checkBlock 236977272 2097144 39623055 r113 (h112 (2097144,39623055) (by decide)) (by decide +kernel)

private def r114 : List (ℕ × ℕ) := [(524286,40061064),(1048572,40148701),(1572858,40236270),(2097144,40323781)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h114 : Good 239074416 r114 :=
  checkBlock 239074416 2097144 39973446 r114 (h113 (2097144,39973446) (by decide)) (by decide +kernel)

private def r115 : List (ℕ × ℕ) := [(524286,40411475),(772106,40452852),(1048572,40499089),(1572858,40586653),(2097144,40674240)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h115 : Good 241171560 r115 :=
  checkBlock 241171560 2097144 40323781 r115 (h114 (2097144,40323781) (by decide)) (by decide +kernel)

private def r116 : List (ℕ × ℕ) := [(524286,40761804),(1048572,40849292),(1572858,40936939),(1589771,40939800),(2097144,41024579)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h116 : Good 243268704 r116 :=
  checkBlock 243268704 2097144 40674240 r116 (h115 (2097144,40674240) (by decide)) (by decide +kernel)

private def r117 : List (ℕ × ℕ) := [(524286,41112132),(1048572,41199700),(1572858,41287384),(2097144,41374936)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h117 : Good 245365848 r117 :=
  checkBlock 245365848 2097144 41024579 r117 (h116 (2097144,41024579) (by decide)) (by decide +kernel)

private def r118 : List (ℕ × ℕ) := [(163640,41402293),(524286,41462595),(1048572,41550199),(1572858,41637689),(2097144,41725233)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h118 : Good 247462992 r118 :=
  checkBlock 247462992 2097144 41374936 r118 (h117 (2097144,41374936) (by decide)) (by decide +kernel)

private def r119 : List (ℕ × ℕ) := [(524286,41812781),(695089,41841354),(1048572,41900335),(1572858,41987876),(2097144,42075500)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h119 : Good 249560136 r119 :=
  checkBlock 249560136 2097144 41725233 r119 (h118 (2097144,41725233) (by decide)) (by decide +kernel)

private def r120 : List (ℕ × ℕ) := [(524286,42163006),(1048572,42250510),(1092028,42257830),(1572858,42338137),(2097144,42425672)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h120 : Good 251657280 r120 :=
  checkBlock 251657280 2097144 42075500 r120 (h119 (2097144,42075500) (by decide)) (by decide +kernel)

private def r121 : List (ℕ × ℕ) := [(524286,42513186),(1048572,42600883),(1355045,42651942),(1572858,42688363),(2097144,42775876)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h121 : Good 253754424 r121 :=
  checkBlock 253754424 2097144 42425672 r121 (h120 (2097144,42425672) (by decide)) (by decide +kernel)

private def r122 : List (ℕ × ℕ) := [(524286,42863482),(1048572,42950893),(1493631,43025278),(1572858,43038467),(2097144,43126084)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h122 : Good 255851568 r122 :=
  checkBlock 255851568 2097144 42775876 r122 (h121 (2097144,42775876) (by decide)) (by decide +kernel)

private def r123 : List (ℕ × ℕ) := [(524286,43213679),(1048572,43301358),(1511244,43378602),(1572858,43388932),(2097144,43476559)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h123 : Good 257948712 r123 :=
  checkBlock 257948712 2097144 43126084 r123 (h122 (2097144,43126084) (by decide)) (by decide +kernel)

private def r124 : List (ℕ × ℕ) := [(524286,43564048),(1048572,43651577),(1418866,43713360),(1572858,43739116),(2097144,43826709)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h124 : Good 260045856 r124 :=
  checkBlock 260045856 2097144 43476559 r124 (h123 (2097144,43476559) (by decide)) (by decide +kernel)

private def r125 : List (ℕ × ℕ) := [(524286,43914273),(1048572,44001787),(1218805,44030287),(1572858,44089350),(2097144,44176975)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h125 : Good 262143000 r125 :=
  checkBlock 262143000 2097144 43826709 r125 (h124 (2097144,43826709) (by decide)) (by decide +kernel)

private def r126 : List (ℕ × ℕ) := [(524286,44264524),(917085,44330152),(1048572,44352056),(1572858,44439632),(2097144,44527179)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h126 : Good 264240144 r126 :=
  checkBlock 264240144 2097144 44176975 r126 (h125 (2097144,44176975) (by decide)) (by decide +kernel)

private def r127 : List (ℕ × ℕ) := [(520052,44614046),(524286,44614758),(1048572,44702290),(1572858,44789832),(2097144,44877374)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h127 : Good 266337288 r127 :=
  checkBlock 266337288 2097144 44527179 r127 (h126 (2097144,44527179) (by decide)) (by decide +kernel)

private def r128 : List (ℕ × ℕ) := [(29158,44882223),(524286,44964940),(1048572,45052377),(1549833,45136117),(1572858,45139948),(2097144,45227546)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h128 : Good 268434432 r128 :=
  checkBlock 268434432 2097144 44877374 r128 (h127 (2097144,44877374) (by decide)) (by decide +kernel)

private def r129 : List (ℕ × ℕ) := [(524286,45315069),(889725,45376067),(1048572,45402554),(1572858,45490115),(2097144,45577572)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h129 : Good 270531576 r129 :=
  checkBlock 270531576 2097144 45227546 r129 (h128 (2097144,45227546) (by decide)) (by decide +kernel)

private def r130 : List (ℕ × ℕ) := [(148611,45602387),(524286,45665135),(1048572,45752700),(1572858,45840203),(2097144,45927710)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h130 : Good 272628720 r130 :=
  checkBlock 272628720 2097144 45577572 r130 (h129 (2097144,45577572) (by decide)) (by decide +kernel)

private def r131 : List (ℕ × ℕ) := [(524286,46015362),(1048572,46102880),(1572858,46190497),(2097144,46278107)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h131 : Good 274725864 r131 :=
  checkBlock 274725864 2097144 45927710 r131 (h130 (2097144,45927710) (by decide)) (by decide +kernel)

private def r132 : List (ℕ × ℕ) := [(524286,46365508),(1048572,46453040),(1572858,46540503),(2097144,46628065)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h132 : Good 276823008 r132 :=
  checkBlock 276823008 2097144 46278107 r132 (h131 (2097144,46278107) (by decide)) (by decide +kernel)

private def r133 : List (ℕ × ℕ) := [(524286,46715659),(551069,46720129),(1048572,46803113),(1572858,46890629),(2097144,46978205)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h133 : Good 278920152 r133 :=
  checkBlock 278920152 2097144 46628065 r133 (h132 (2097144,46628065) (by decide)) (by decide +kernel)

private def r134 : List (ℕ × ℕ) := [(524286,47065739),(1048572,47153254),(1572858,47240758),(2097144,47328263)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h134 : Good 281017296 r134 :=
  checkBlock 281017296 2097144 46978205 r134 (h133 (2097144,46978205) (by decide)) (by decide +kernel)

private def r135 : List (ℕ × ℕ) := [(524286,47415800),(1048572,47503352),(1082271,47508996),(1572858,47590941),(2097144,47678305)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h135 : Good 283114440 r135 :=
  checkBlock 283114440 2097144 47328263 r135 (h134 (2097144,47328263) (by decide)) (by decide +kernel)

private def r136 : List (ℕ × ℕ) := [(524286,47765836),(1048572,47853394),(1572858,47940972),(2097144,48028422)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h136 : Good 285211584 r136 :=
  checkBlock 285211584 2097144 47678305 r136 (h135 (2097144,47678305) (by decide)) (by decide +kernel)

private def r137 : List (ℕ × ℕ) := [(197555,48061430),(524286,48115956),(1048572,48203562),(1572858,48291038),(2097144,48378457)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h137 : Good 287308728 r137 :=
  checkBlock 287308728 2097144 48028422 r137 (h136 (2097144,48028422) (by decide)) (by decide +kernel)

private def r138 : List (ℕ × ℕ) := [(414174,48447575),(524286,48465995),(1048572,48553503),(1572858,48641005),(2028357,48717019),(2097144,48728500)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h138 : Good 289405872 r138 :=
  checkBlock 289405872 2097144 48378457 r138 (h137 (2097144,48378457) (by decide)) (by decide +kernel)

private def r139 : List (ℕ × ℕ) := [(524286,48815965),(1048572,48903467),(1060545,48905462),(1572858,48990914),(1838595,49035293),(2097144,49078460)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h139 : Good 291503016 r139 :=
  checkBlock 291503016 2097144 48728500 r139 (h138 (2097144,48728500) (by decide)) (by decide +kernel)

private def r140 : List (ℕ × ℕ) := [(281773,49125578),(524286,49165962),(652444,49187318),(904327,49229400),(1048572,49253432),(1085207,49259551),(1212355,49280788),(1300543,49295471),(1364659,49306203),(1411209,49314002),(1443870,49319441),(1469216,49323643),(1485404,49326319),(1494970,49327961),(1501383,49329026),(1506532,49329869),(1510132,49330498),(1513685,49331081),(1515661,49331412),(1516687,49331569),(1517419,49331693),(1518198,49331823),(1518559,49331879),(1518587,49331883),(1518721,49331910)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem h140 : Good 293600160 r140 :=
  checkBlock 293600160 1518721 49078460 r140 (h139 (2097144,49078460) (by decide)) (by decide +kernel)

theorem rough286166 : Fc 839 ((286166+1)/2) = 24787 :=
  h0 (143083,24787) (by decide)

theorem rough685062 : Fc 839 ((685062+1)/2) = 55294 :=
  h0 (342531,55294) (by decide)

theorem rough33629361 : Fc 839 ((33629361+1)/2) = 2767187 :=
  h8 (37529,2767187) (by decide)

theorem rough36764144 : Fc 839 ((36764144+1)/2) = 3028719 :=
  h8 (1604920,3028719) (by decide)

theorem rough39826983 : Fc 839 ((39826983+1)/2) = 3284645 :=
  h9 (1039196,3284645) (by decide)

theorem rough51187403 : Fc 839 ((51187403+1)/2) = 4234298 :=
  h12 (427974,4234298) (by decide)

theorem rough94085016 : Fc 839 ((94085016+1)/2) = 7826718 :=
  h22 (905340,7826718) (by decide)

theorem rough94085731 : Fc 839 ((94085731+1)/2) = 7826776 :=
  h22 (905698,7826776) (by decide)

theorem rough102819660 : Fc 839 ((102819660+1)/2) = 8558756 :=
  h24 (1078374,8558756) (by decide)

theorem rough109391712 : Fc 839 ((109391712+1)/2) = 9109653 :=
  h26 (170112,9109653) (by decide)

theorem rough115796436 : Fc 839 ((115796436+1)/2) = 9646344 :=
  h27 (1275330,9646344) (by decide)

theorem rough118537034 : Fc 839 ((118537034+1)/2) = 9876112 :=
  h28 (548485,9876112) (by decide)

theorem rough122010216 : Fc 839 ((122010216+1)/2) = 10167203 :=
  h29 (187932,10167203) (by decide)

theorem rough128023152 : Fc 839 ((128023152+1)/2) = 10671197 :=
  h30 (1097256,10671197) (by decide)

theorem rough132752131 : Fc 839 ((132752131+1)/2) = 11067674 :=
  h31 (1364602,11067674) (by decide)

theorem rough139423848 : Fc 839 ((139423848+1)/2) = 11626831 :=
  h33 (506172,11626831) (by decide)

theorem rough144796056 : Fc 839 ((144796056+1)/2) = 12077246 :=
  h34 (1095132,12077246) (by decide)

theorem rough149950950 : Fc 839 ((149950950+1)/2) = 12509144 :=
  h35 (1575435,12509144) (by decide)

theorem rough154883688 : Fc 839 ((154883688+1)/2) = 12922497 :=
  h36 (1944660,12922497) (by decide)

theorem rough159591588 : Fc 839 ((159591588+1)/2) = 13317051 :=
  h38 (104322,13317051) (by decide)

theorem rough168357858 : Fc 839 ((168357858+1)/2) = 14051771 :=
  h40 (293169,14051771) (by decide)

theorem rough172424328 : Fc 839 ((172424328+1)/2) = 14392646 :=
  h41 (229260,14392646) (by decide)

theorem rough176289900 : Fc 839 ((176289900+1)/2) = 14716612 :=
  h42 (64902,14716612) (by decide)

theorem rough179957220 : Fc 839 ((179957220+1)/2) = 15024085 :=
  h42 (1898562,15024085) (by decide)

theorem rough183436296 : Fc 839 ((183436296+1)/2) = 15315360 :=
  h43 (1540956,15315360) (by decide)

theorem rough186720288 : Fc 839 ((186720288+1)/2) = 15590672 :=
  h44 (1085808,15590672) (by decide)

theorem rough189831444 : Fc 839 ((189831444+1)/2) = 15851337 :=
  h45 (544242,15851337) (by decide)

theorem rough195537822 : Fc 839 ((195537822+1)/2) = 16329566 :=
  h46 (1300287,16329566) (by decide)

theorem rough198152034 : Fc 839 ((198152034+1)/2) = 16548441 :=
  h47 (510249,16548441) (by decide)

theorem rough221015415 : Fc 839 ((221015415+1)/2) = 18463765 :=
  h52 (1456220,18463765) (by decide)

theorem rough230605566 : Fc 839 ((230605566+1)/2) = 19267125 :=
  h54 (2057007,19267125) (by decide)

theorem rough233251278 : Fc 839 ((233251278+1)/2) = 19488734 :=
  h55 (1282719,19488734) (by decide)

theorem rough234868542 : Fc 839 ((234868542+1)/2) = 19624170 :=
  h55 (2091351,19624170) (by decide)

theorem rough236360598 : Fc 839 ((236360598+1)/2) = 19749158 :=
  h56 (740235,19749158) (by decide)

theorem rough236806008 : Fc 839 ((236806008+1)/2) = 19786437 :=
  h56 (962940,19786437) (by decide)

theorem rough237087762 : Fc 839 ((237087762+1)/2) = 19810072 :=
  h56 (1103817,19810072) (by decide)

theorem rough237266592 : Fc 839 ((237266592+1)/2) = 19825061 :=
  h56 (1193232,19825061) (by decide)

theorem rough237377904 : Fc 839 ((237377904+1)/2) = 19834425 :=
  h56 (1248888,19834425) (by decide)

theorem rough237446772 : Fc 839 ((237446772+1)/2) = 19840187 :=
  h56 (1283322,19840187) (by decide)

theorem rough237487380 : Fc 839 ((237487380+1)/2) = 19843574 :=
  h56 (1303626,19843574) (by decide)

theorem rough237512508 : Fc 839 ((237512508+1)/2) = 19845684 :=
  h56 (1316190,19845684) (by decide)

theorem rough237529698 : Fc 839 ((237529698+1)/2) = 19847133 :=
  h56 (1324785,19847133) (by decide)

theorem rough237541812 : Fc 839 ((237541812+1)/2) = 19848161 :=
  h56 (1330842,19848161) (by decide)

theorem rough237551172 : Fc 839 ((237551172+1)/2) = 19848938 :=
  h56 (1335522,19848938) (by decide)

theorem rough237557364 : Fc 839 ((237557364+1)/2) = 19849461 :=
  h56 (1338618,19849461) (by decide)

theorem rough237559938 : Fc 839 ((237559938+1)/2) = 19849683 :=
  h56 (1339905,19849683) (by decide)

theorem rough237560442 : Fc 839 ((237560442+1)/2) = 19849722 :=
  h56 (1340157,19849722) (by decide)

theorem rough237560568 : Fc 839 ((237560568+1)/2) = 19849732 :=
  h56 (1340220,19849732) (by decide)

theorem rough237560856 : Fc 839 ((237560856+1)/2) = 19849760 :=
  h56 (1340364,19849760) (by decide)

theorem rough237561234 : Fc 839 ((237561234+1)/2) = 19849795 :=
  h56 (1340553,19849795) (by decide)

theorem rough237562980 : Fc 839 ((237562980+1)/2) = 19849947 :=
  h56 (1341426,19849947) (by decide)

theorem rough237564456 : Fc 839 ((237564456+1)/2) = 19850069 :=
  h56 (1342164,19850069) (by decide)

theorem rough237566472 : Fc 839 ((237566472+1)/2) = 19850250 :=
  h56 (1343172,19850250) (by decide)

theorem rough237568722 : Fc 839 ((237568722+1)/2) = 19850438 :=
  h56 (1344297,19850438) (by decide)

theorem rough237570324 : Fc 839 ((237570324+1)/2) = 19850576 :=
  h56 (1345098,19850576) (by decide)

theorem rough237571548 : Fc 839 ((237571548+1)/2) = 19850670 :=
  h56 (1345710,19850670) (by decide)

theorem rough249968470 : Fc 839 ((249968470+1)/2) = 20888890 :=
  h59 (1252739,20888890) (by decide)

theorem rough264129227 : Fc 839 ((264129227+1)/2) = 22074426 :=
  h62 (2041686,22074426) (by decide)

theorem rough278020431 : Fc 839 ((278020431+1)/2) = 23237548 :=
  h66 (598712,23237548) (by decide)

theorem rough291614703 : Fc 839 ((291614703+1)/2) = 24375395 :=
  h69 (1104416,24375395) (by decide)

theorem rough304876969 : Fc 839 ((304876969+1)/2) = 25485646 :=
  h72 (1444117,25485646) (by decide)

theorem rough317792219 : Fc 839 ((317792219+1)/2) = 26566463 :=
  h75 (1610310,26566463) (by decide)

theorem rough330342688 : Fc 839 ((330342688+1)/2) = 27616541 :=
  h78 (1594112,27616541) (by decide)

theorem rough342505158 : Fc 839 ((342505158+1)/2) = 28634050 :=
  h81 (1383915,28634050) (by decide)

theorem rough354277140 : Fc 839 ((354277140+1)/2) = 29618735 :=
  h84 (978474,29618735) (by decide)

theorem rough365648279 : Fc 839 ((365648279+1)/2) = 30569831 :=
  h87 (372612,30569831) (by decide)

theorem rough376611773 : Fc 839 ((376611773+1)/2) = 31486704 :=
  h89 (1660071,31486704) (by decide)

theorem rough387169636 : Fc 839 ((387169636+1)/2) = 32369664 :=
  h92 (647570,32369664) (by decide)

theorem rough397326352 : Fc 839 ((397326352+1)/2) = 33218780 :=
  h94 (1531640,33218780) (by decide)

theorem rough407074454 : Fc 839 ((407074454+1)/2) = 34033691 :=
  h97 (114259,34033691) (by decide)

theorem rough416426311 : Fc 839 ((416426311+1)/2) = 34815609 :=
  h99 (595900,34815609) (by decide)

theorem rough425382132 : Fc 839 ((425382132+1)/2) = 35564220 :=
  h101 (879522,35564220) (by decide)

theorem rough433951892 : Fc 839 ((433951892+1)/2) = 36280373 :=
  h103 (970114,36280373) (by decide)

theorem rough442136883 : Fc 839 ((442136883+1)/2) = 36964452 :=
  h105 (868322,36964452) (by decide)

theorem rough449957074 : Fc 839 ((449957074+1)/2) = 37618001 :=
  h107 (584129,37618001) (by decide)

theorem rough457419172 : Fc 839 ((457419172+1)/2) = 38241535 :=
  h109 (120890,38241535) (by decide)

theorem rough464532012 : Fc 839 ((464532012+1)/2) = 38835850 :=
  h110 (1580166,38835850) (by decide)

theorem rough471306557 : Fc 839 ((471306557+1)/2) = 39401841 :=
  h112 (773151,39401841) (by decide)

theorem rough477756544 : Fc 839 ((477756544+1)/2) = 39940629 :=
  h113 (1901000,39940629) (by decide)

theorem rough483887331 : Fc 839 ((483887331+1)/2) = 40452852 :=
  h115 (772106,40452852) (by decide)

theorem rough489716949 : Fc 839 ((489716949+1)/2) = 40939800 :=
  h116 (1589771,40939800) (by decide)

theorem rough495253264 : Fc 839 ((495253264+1)/2) = 41402293 :=
  h118 (163640,41402293) (by decide)

theorem rough500510450 : Fc 839 ((500510450+1)/2) = 41841354 :=
  h119 (695089,41841354) (by decide)

theorem rough505498615 : Fc 839 ((505498615+1)/2) = 42257830 :=
  h120 (1092028,42257830) (by decide)

theorem rough510218937 : Fc 839 ((510218937+1)/2) = 42651942 :=
  h121 (1355045,42651942) (by decide)

theorem rough514690397 : Fc 839 ((514690397+1)/2) = 43025278 :=
  h122 (1493631,43025278) (by decide)

theorem rough518919911 : Fc 839 ((518919911+1)/2) = 43378602 :=
  h123 (1511244,43378602) (by decide)

theorem rough522929443 : Fc 839 ((522929443+1)/2) = 43713360 :=
  h124 (1418866,43713360) (by decide)

theorem rough526723610 : Fc 839 ((526723610+1)/2) = 44030287 :=
  h125 (1218805,44030287) (by decide)

theorem rough530314458 : Fc 839 ((530314458+1)/2) = 44330152 :=
  h126 (917085,44330152) (by decide)

theorem rough533714679 : Fc 839 ((533714679+1)/2) = 44614046 :=
  h127 (520052,44614046) (by decide)

theorem rough536927180 : Fc 839 ((536927180+1)/2) = 44882223 :=
  h128 (29158,44882223) (by decide)

theorem rough539968529 : Fc 839 ((539968529+1)/2) = 45136117 :=
  h128 (1549833,45136117) (by decide)

theorem rough542842602 : Fc 839 ((542842602+1)/2) = 45376067 :=
  h129 (889725,45376067) (by decide)

theorem rough545554662 : Fc 839 ((545554662+1)/2) = 45602387 :=
  h130 (148611,45602387) (by decide)

theorem rough558942442 : Fc 839 ((558942442+1)/2) = 46720129 :=
  h133 (551069,46720129) (by decide)

theorem rough568393422 : Fc 839 ((568393422+1)/2) = 47508996 :=
  h135 (1082271,47508996) (by decide)

theorem rough575012566 : Fc 839 ((575012566+1)/2) = 48061430 :=
  h137 (197555,48061430) (by decide)

theorem rough579640092 : Fc 839 ((579640092+1)/2) = 48447575 :=
  h138 (414174,48447575) (by decide)

theorem rough582868458 : Fc 839 ((582868458+1)/2) = 48717019 :=
  h138 (2028357,48717019) (by decide)

theorem rough585127121 : Fc 839 ((585127121+1)/2) = 48905462 :=
  h139 (1060545,48905462) (by decide)

theorem rough586683221 : Fc 839 ((586683221+1)/2) = 49035293 :=
  h139 (1838595,49035293) (by decide)

theorem rough587763865 : Fc 839 ((587763865+1)/2) = 49125578 :=
  h140 (281773,49125578) (by decide)

theorem rough588505207 : Fc 839 ((588505207+1)/2) = 49187318 :=
  h140 (652444,49187318) (by decide)

theorem rough589008973 : Fc 839 ((589008973+1)/2) = 49229400 :=
  h140 (904327,49229400) (by decide)

theorem rough589370733 : Fc 839 ((589370733+1)/2) = 49259551 :=
  h140 (1085207,49259551) (by decide)

theorem rough589625029 : Fc 839 ((589625029+1)/2) = 49280788 :=
  h140 (1212355,49280788) (by decide)

theorem rough589801406 : Fc 839 ((589801406+1)/2) = 49295471 :=
  h140 (1300543,49295471) (by decide)

theorem rough589929637 : Fc 839 ((589929637+1)/2) = 49306203 :=
  h140 (1364659,49306203) (by decide)

theorem rough590022737 : Fc 839 ((590022737+1)/2) = 49314002 :=
  h140 (1411209,49314002) (by decide)

theorem rough590088059 : Fc 839 ((590088059+1)/2) = 49319441 :=
  h140 (1443870,49319441) (by decide)

theorem rough590138751 : Fc 839 ((590138751+1)/2) = 49323643 :=
  h140 (1469216,49323643) (by decide)

theorem rough590171127 : Fc 839 ((590171127+1)/2) = 49326319 :=
  h140 (1485404,49326319) (by decide)

theorem rough590190260 : Fc 839 ((590190260+1)/2) = 49327961 :=
  h140 (1494970,49327961) (by decide)

theorem rough590203085 : Fc 839 ((590203085+1)/2) = 49329026 :=
  h140 (1501383,49329026) (by decide)

theorem rough590213383 : Fc 839 ((590213383+1)/2) = 49329869 :=
  h140 (1506532,49329869) (by decide)

theorem rough590220584 : Fc 839 ((590220584+1)/2) = 49330498 :=
  h140 (1510132,49330498) (by decide)

theorem rough590227690 : Fc 839 ((590227690+1)/2) = 49331081 :=
  h140 (1513685,49331081) (by decide)

theorem rough590231642 : Fc 839 ((590231642+1)/2) = 49331412 :=
  h140 (1515661,49331412) (by decide)

theorem rough590233694 : Fc 839 ((590233694+1)/2) = 49331569 :=
  h140 (1516687,49331569) (by decide)

theorem rough590235157 : Fc 839 ((590235157+1)/2) = 49331693 :=
  h140 (1517419,49331693) (by decide)

theorem rough590236715 : Fc 839 ((590236715+1)/2) = 49331823 :=
  h140 (1518198,49331823) (by decide)

theorem rough590237437 : Fc 839 ((590237437+1)/2) = 49331879 :=
  h140 (1518559,49331879) (by decide)

theorem rough590237494 : Fc 839 ((590237494+1)/2) = 49331883 :=
  h140 (1518587,49331883) (by decide)

theorem rough590237761 : Fc 839 ((590237761+1)/2) = 49331910 :=
  h140 (1518721,49331910) (by decide)

end W854.FixedRough

#print axioms W854.FixedRough.rough590237761
