import WideRanks

/-! Shared survivor counts for the 125 upper-rank trajectory anchors.
The 141 physical sieves use the segment evaluation of @tushargupta-hy.
Each gap between consecutive certified offsets is at most 524286. -/

namespace W854.FixedMaskControls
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

private def r0 : List (ℕ × ℕ) := [(143083,24787),(342531,55294),(524286,82662),(1048572,164123),(1572858,247313),(2097144,331516)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block0 (previous : Fc 839 0 = 0) : Good 0 r0 :=
  checkBlock 0 2097144 0 r0 previous (by decide +kernel)

private def r140 : List (ℕ × ℕ) := [(281773,49125578),(524286,49165962),(652444,49187318),(904327,49229400),(1048572,49253432),(1085207,49259551),(1212355,49280788),(1300543,49295471),(1364659,49306203),(1411209,49314002),(1443870,49319441),(1469216,49323643),(1485404,49326319),(1494970,49327961),(1501383,49329026),(1506532,49329869),(1510132,49330498),(1513685,49331081),(1515661,49331412),(1516687,49331569),(1517419,49331693),(1518198,49331823),(1518559,49331879),(1518587,49331883),(1518721,49331910)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block140 (previous : Fc 839 293600160 = 49078460) : Good 293600160 r140 :=
  checkBlock 293600160 1518721 49078460 r140 previous (by decide +kernel)

private def r56 : List (ℕ × ℕ) := [(524286,19712903),(740235,19749158),(962940,19786437),(1048572,19800818),(1103817,19810072),(1193232,19825061),(1248888,19834425),(1283322,19840187),(1303626,19843574),(1316190,19845684),(1324785,19847133),(1330842,19848161),(1335522,19848938),(1338618,19849461),(1339905,19849683),(1340157,19849722),(1340220,19849732),(1340364,19849760),(1340553,19849795),(1341426,19849947),(1342164,19850069),(1343172,19850250),(1344297,19850438),(1345098,19850576),(1345710,19850670),(1572858,19888735),(2097144,19976559)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block56 (previous : Fc 839 117440064 = 19625142) : Good 117440064 r56 :=
  checkBlock 117440064 2097144 19625142 r56 previous (by decide +kernel)

end W854.FixedMaskControls

#print axioms W854.FixedMaskControls.block0
#print axioms W854.FixedMaskControls.block140
#print axioms W854.FixedMaskControls.block56
