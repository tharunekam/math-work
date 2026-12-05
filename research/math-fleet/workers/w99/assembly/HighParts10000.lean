namespace W99.HighParts
open SevenHigh
def Discharge (P : Finset Nat) (hs : List (List Nat × Nat)) :=
  ∀ X N, (X,N) ∈ hs → St P X [3] N → False
private theorem empty {P : Finset Nat} : Discharge P [] := by
  intro X N hm; simp at hm
private theorem cons {P : Finset Nat} {X : List Nat} {N : Nat} {hs : List (List Nat × Nat)}
    (h : St P X [3] N → False) (t : Discharge P hs) : Discharge P ((X,N)::hs) := by
  intro Y M hm st
  rcases List.mem_cons.mp hm with he | hr
  · have he' : Y = X ∧ M = N := Prod.mk.inj he
    obtain ⟨rfl,rfl⟩ := he'
    exact h st
  · exact t Y M hr st
private def s121H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s121T : SevenHighGlobal.sharpCheck s121H 28 [6007, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 6008 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s121H 28 [6007, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 6008) = true := by decide +kernel
private theorem s121C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [6007, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 6008 → False := by
  apply SevenHighGlobal.sharpSound C s121H _ 28 _ _ _ s121T
  exact empty
private def s120H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s120T : SevenHighGlobal.sharpCheck s120H 24 [1048573, 783421, 524287, 391711, 154591, 131071, 16381, 12241, 8191, 6121, 5503, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1048574 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s120H 24 [1048573, 783421, 524287, 391711, 154591, 131071, 16381, 12241, 8191, 6121, 5503, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1048574) = true := by decide +kernel
private theorem s120C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [1048573, 783421, 524287, 391711, 154591, 131071, 16381, 12241, 8191, 6121, 5503, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 1048574 → False := by
  apply SevenHighGlobal.sharpSound C s120H _ 24 _ _ _ s120T
  exact empty
private def s119H : List (List Nat × Nat) := [([1048573, 783421, 524287, 391711, 154591, 131071, 16381, 12241, 8191, 6121, 5503, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 1048574)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s119T : SevenHighGlobal.sharpCheck s119H 28 [391711, 154591, 131071, 16381, 12241, 8191, 6121, 5503, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 391712 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s119H 28 [391711, 154591, 131071, 16381, 12241, 8191, 6121, 5503, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 391712) = true := by decide +kernel
private theorem s119C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [391711, 154591, 131071, 16381, 12241, 8191, 6121, 5503, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 391712 → False := by
  apply SevenHighGlobal.sharpSound C s119H _ 28 _ _ _ s119T
  exact cons (s120C C) empty
private def s118H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s118T : SevenHighGlobal.sharpCheck s118H 24 [524287, 154591, 131071, 15607, 12241, 8191, 6121, 5503, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 524288 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s118H 24 [524287, 154591, 131071, 15607, 12241, 8191, 6121, 5503, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 524288) = true := by decide +kernel
private theorem s118C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [524287, 154591, 131071, 15607, 12241, 8191, 6121, 5503, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 524288 → False := by
  apply SevenHighGlobal.sharpSound C s118H _ 24 _ _ _ s118T
  exact empty
private def s117H : List (List Nat × Nat) := [([524287, 154591, 131071, 15607, 12241, 8191, 6121, 5503, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 524288)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s117T : SevenHighGlobal.sharpCheck s117H 27 [154591, 131071, 15607, 12241, 8191, 6121, 5503, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 154592 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s117H 27 [154591, 131071, 15607, 12241, 8191, 6121, 5503, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 154592) = true := by decide +kernel
private theorem s117C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [154591, 131071, 15607, 12241, 8191, 6121, 5503, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 154592 → False := by
  apply SevenHighGlobal.sharpSound C s117H _ 27 _ _ _ s117T
  exact cons (s118C C) empty
private def s116H : List (List Nat × Nat) := [([154591, 131071, 15607, 12241, 8191, 6121, 5503, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 154592)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s116T : SevenHighGlobal.sharpCheck s116H 29 [15607, 12241, 8191, 6121, 5503, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 15608 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s116H 29 [15607, 12241, 8191, 6121, 5503, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 15608) = true := by decide +kernel
private theorem s116C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [15607, 12241, 8191, 6121, 5503, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 15608 → False := by
  apply SevenHighGlobal.sharpSound C s116H _ 29 _ _ _ s116T
  exact cons (s117C C) empty
private def s115H : List (List Nat × Nat) := [([15607, 12241, 8191, 6121, 5503, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 15608), ([391711, 154591, 131071, 16381, 12241, 8191, 6121, 5503, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 391712), ([6007, 4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 6008)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s115T : SevenHighGlobal.sharpCheck s115H 36 [4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 4832 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s115H 36 [4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 4832) = true := by decide +kernel
private theorem s115C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 4832 → False := by
  apply SevenHighGlobal.sharpSound C s115H _ 36 _ _ _ s115T
  exact cons (s116C C) (cons (s119C C) (cons (s121C C) empty))
private def s114H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s114T : SevenHighGlobal.sharpCheck s114H 27 [6121, 4831, 3061, 1663, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 6122 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s114H 27 [6121, 4831, 3061, 1663, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 6122) = true := by decide +kernel
private theorem s114C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [6121, 4831, 3061, 1663, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 6122 → False := by
  apply SevenHighGlobal.sharpSound C s114H _ 27 _ _ _ s114T
  exact empty
private def s113H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s113T : SevenHighGlobal.sharpCheck s113H 26 [5503, 4831, 3061, 1663, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 5504 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s113H 26 [5503, 4831, 3061, 1663, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 5504) = true := by decide +kernel
private theorem s113C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [5503, 4831, 3061, 1663, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 5504 → False := by
  apply SevenHighGlobal.sharpSound C s113H _ 26 _ _ _ s113T
  exact empty
private def s112H : List (List Nat × Nat) := [([5503, 4831, 3061, 1663, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 5504), ([6121, 4831, 3061, 1663, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 6122)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s112T : SevenHighGlobal.sharpCheck s112H 29 [3061, 1663, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 3062 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s112H 29 [3061, 1663, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 3062) = true := by decide +kernel
private theorem s112C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [3061, 1663, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 3062 → False := by
  apply SevenHighGlobal.sharpSound C s112H _ 29 _ _ _ s112T
  exact cons (s113C C) (cons (s114C C) empty)
private def s111H : List (List Nat × Nat) := [([3061, 1663, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 3062)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s111T : SevenHighGlobal.sharpCheck s111H 30 [1663, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1664 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s111H 30 [1663, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1664) = true := by decide +kernel
private theorem s111C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [1663, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 1664 → False := by
  apply SevenHighGlobal.sharpSound C s111H _ 30 _ _ _ s111T
  exact cons (s112C C) empty
private def s110H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s110T : SevenHighGlobal.sharpCheck s110H 24 [262111, 131071, 15583, 12241, 8191, 6121, 5503, 3061, 1531, 487, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 262112 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s110H 24 [262111, 131071, 15583, 12241, 8191, 6121, 5503, 3061, 1531, 487, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 262112) = true := by decide +kernel
private theorem s110C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [262111, 131071, 15583, 12241, 8191, 6121, 5503, 3061, 1531, 487, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 262112 → False := by
  apply SevenHighGlobal.sharpSound C s110H _ 24 _ _ _ s110T
  exact empty
private def s109H : List (List Nat × Nat) := [([262111, 131071, 15583, 12241, 8191, 6121, 5503, 3061, 1531, 487, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 262112)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s109T : SevenHighGlobal.sharpCheck s109H 28 [15583, 12241, 8191, 6121, 5503, 3061, 1531, 487, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 15584 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s109H 28 [15583, 12241, 8191, 6121, 5503, 3061, 1531, 487, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 15584) = true := by decide +kernel
private theorem s109C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [15583, 12241, 8191, 6121, 5503, 3061, 1531, 487, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 15584 → False := by
  apply SevenHighGlobal.sharpSound C s109H _ 28 _ _ _ s109T
  exact cons (s110C C) empty
private def s108H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s108T : SevenHighGlobal.sharpCheck s108H 27 [4831, 3061, 1531, 487, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 4832 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s108H 27 [4831, 3061, 1531, 487, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 4832) = true := by decide +kernel
private theorem s108C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [4831, 3061, 1531, 487, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 4832 → False := by
  apply SevenHighGlobal.sharpSound C s108H _ 27 _ _ _ s108T
  exact empty
private def s107H : List (List Nat × Nat) := [([4831, 3061, 1531, 487, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 4832), ([15583, 12241, 8191, 6121, 5503, 3061, 1531, 487, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 15584)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s107T : SevenHighGlobal.sharpCheck s107H 34 [1531, 487, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1532 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s107H 34 [1531, 487, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1532) = true := by decide +kernel
private theorem s107C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [1531, 487, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 1532 → False := by
  apply SevenHighGlobal.sharpSound C s107H _ 34 _ _ _ s107T
  exact cons (s108C C) (cons (s109C C) empty)
private def s106H : List (List Nat × Nat) := [([1531, 487, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 1532), ([1663, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 1664), ([4831, 3061, 1951, 1531, 751, 383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 4832)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s106T : SevenHighGlobal.sharpCheck s106H 41 [383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 384 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s106H 41 [383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 384) = true := by decide +kernel
private theorem s106C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 384 → False := by
  apply SevenHighGlobal.sharpSound C s106H _ 41 _ _ _ s106T
  exact cons (s107C C) (cons (s111C C) (cons (s115C C) empty))
private def s105H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s105T : SevenHighGlobal.sharpCheck s105H 25 [249727, 154591, 131071, 8191, 5503, 4831, 1951, 191, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 249728 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s105H 25 [249727, 154591, 131071, 8191, 5503, 4831, 1951, 191, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 249728) = true := by decide +kernel
private theorem s105C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [249727, 154591, 131071, 8191, 5503, 4831, 1951, 191, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 249728 → False := by
  apply SevenHighGlobal.sharpSound C s105H _ 25 _ _ _ s105T
  exact empty
private def s104H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s104T : SevenHighGlobal.sharpCheck s104H 29 [1663, 191, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1664 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s104H 29 [1663, 191, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1664) = true := by decide +kernel
private theorem s104C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [1663, 191, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 1664 → False := by
  apply SevenHighGlobal.sharpSound C s104H _ 29 _ _ _ s104T
  exact empty
private def s103H : List (List Nat × Nat) := [([1663, 191, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 1664), ([249727, 154591, 131071, 8191, 5503, 4831, 1951, 191, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 249728)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s103T : SevenHighGlobal.sharpCheck s103H 32 [191, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 192 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s103H 32 [191, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 192) = true := by decide +kernel
private theorem s103C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [191, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 192 → False := by
  apply SevenHighGlobal.sharpSound C s103H _ 32 _ _ _ s103T
  exact cons (s104C C) (cons (s105C C) empty)
private def s102H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s102T : SevenHighGlobal.sharpCheck s102H 26 [751, 383, 151, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 752 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s102H 26 [751, 383, 151, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 752) = true := by decide +kernel
private theorem s102C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [751, 383, 151, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 752 → False := by
  apply SevenHighGlobal.sharpSound C s102H _ 26 _ _ _ s102T
  exact empty
private def s101H : List (List Nat × Nat) := [([751, 383, 151, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 752)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s101T : SevenHighGlobal.sharpCheck s101H 30 [383, 151, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 384 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s101H 30 [383, 151, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 384) = true := by decide +kernel
private theorem s101C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [383, 151, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 384 → False := by
  apply SevenHighGlobal.sharpSound C s101H _ 30 _ _ _ s101T
  exact cons (s102C C) empty
private def s100H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s100T : SevenHighGlobal.sharpCheck s100H 24 [1951, 823, 751, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1952 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s100H 24 [1951, 823, 751, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1952) = true := by decide +kernel
private theorem s100C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [1951, 823, 751, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 1952 → False := by
  apply SevenHighGlobal.sharpSound C s100H _ 24 _ _ _ s100T
  exact empty
private def s99H : List (List Nat × Nat) := [([1951, 823, 751, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 1952)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s99T : SevenHighGlobal.sharpCheck s99H 27 [751, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 752 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s99H 27 [751, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 752) = true := by decide +kernel
private theorem s99C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [751, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 752 → False := by
  apply SevenHighGlobal.sharpSound C s99H _ 27 _ _ _ s99T
  exact cons (s100C C) empty
private def s98H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s98T : SevenHighGlobal.sharpCheck s98H 26 [1213, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1214 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s98H 26 [1213, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1214) = true := by decide +kernel
private theorem s98C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [1213, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 1214 → False := by
  apply SevenHighGlobal.sharpSound C s98H _ 26 _ _ _ s98T
  exact empty
private def s97H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s97T : SevenHighGlobal.sharpCheck s97H 28 [524287, 131071, 19423, 8191, 6143, 823, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 524288 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s97H 28 [524287, 131071, 19423, 8191, 6143, 823, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 524288) = true := by decide +kernel
private theorem s97C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [524287, 131071, 19423, 8191, 6143, 823, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 524288 → False := by
  apply SevenHighGlobal.sharpSound C s97H _ 28 _ _ _ s97T
  exact empty
private def s96H : List (List Nat × Nat) := [([524287, 131071, 19423, 8191, 6143, 823, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 524288)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s96T : SevenHighGlobal.sharpCheck s96H 30 [19423, 8191, 6143, 823, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 19424 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s96H 30 [19423, 8191, 6143, 823, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 19424) = true := by decide +kernel
private theorem s96C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [19423, 8191, 6143, 823, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 19424 → False := by
  apply SevenHighGlobal.sharpSound C s96H _ 30 _ _ _ s96T
  exact cons (s97C C) empty
private def s95H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s95T : SevenHighGlobal.sharpCheck s95H 26 [5503, 823, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 5504 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s95H 26 [5503, 823, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 5504) = true := by decide +kernel
private theorem s95C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [5503, 823, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 5504 → False := by
  apply SevenHighGlobal.sharpSound C s95H _ 26 _ _ _ s95T
  exact empty
private def s94H : List (List Nat × Nat) := [([5503, 823, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 5504), ([19423, 8191, 6143, 823, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 19424)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s94T : SevenHighGlobal.sharpCheck s94H 33 [823, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 824 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s94H 33 [823, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 824) = true := by decide +kernel
private theorem s94C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [823, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 824 → False := by
  apply SevenHighGlobal.sharpSound C s94H _ 33 _ _ _ s94T
  exact cons (s95C C) (cons (s96C C) empty)
private def s93H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s93T : SevenHighGlobal.sharpCheck s93H 27 [26161, 19423, 8191, 751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 26162 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s93H 27 [26161, 19423, 8191, 751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 26162) = true := by decide +kernel
private theorem s93C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [26161, 19423, 8191, 751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 26162 → False := by
  apply SevenHighGlobal.sharpSound C s93H _ 27 _ _ _ s93T
  exact empty
private def s92H : List (List Nat × Nat) := [([26161, 19423, 8191, 751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 26162)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s92T : SevenHighGlobal.sharpCheck s92H 28 [19423, 8191, 751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 19424 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s92H 28 [19423, 8191, 751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 19424) = true := by decide +kernel
private theorem s92C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [19423, 8191, 751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 19424 → False := by
  apply SevenHighGlobal.sharpSound C s92H _ 28 _ _ _ s92T
  exact cons (s93C C) empty
private def s91H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s91T : SevenHighGlobal.sharpCheck s91H 26 [16381, 8191, 751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 16382 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s91H 26 [16381, 8191, 751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 16382) = true := by decide +kernel
private theorem s91C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [16381, 8191, 751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 16382 → False := by
  apply SevenHighGlobal.sharpSound C s91H _ 26 _ _ _ s91T
  exact empty
private def s90H : List (List Nat × Nat) := [([16381, 8191, 751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 16382), ([19423, 8191, 751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 19424)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s90T : SevenHighGlobal.sharpCheck s90H 29 [8191, 751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 8192 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s90H 29 [8191, 751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 8192) = true := by decide +kernel
private theorem s90C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [8191, 751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 8192 → False := by
  apply SevenHighGlobal.sharpSound C s90H _ 29 _ _ _ s90T
  exact cons (s91C C) (cons (s92C C) empty)
private def s89H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s89T : SevenHighGlobal.sharpCheck s89H 26 [6143, 751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 6144 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s89H 26 [6143, 751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 6144) = true := by decide +kernel
private theorem s89C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [6143, 751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 6144 → False := by
  apply SevenHighGlobal.sharpSound C s89H _ 26 _ _ _ s89T
  exact empty
private def s88H : List (List Nat × Nat) := [([6143, 751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 6144), ([8191, 751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 8192)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s88T : SevenHighGlobal.sharpCheck s88H 30 [751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 752 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s88H 30 [751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 752) = true := by decide +kernel
private theorem s88C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 752 → False := by
  apply SevenHighGlobal.sharpSound C s88H _ 30 _ _ _ s88T
  exact cons (s89C C) (cons (s90C C) empty)
private def s87H : List (List Nat × Nat) := [([751, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 752), ([823, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 824), ([1213, 607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 1214)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s87T : SevenHighGlobal.sharpCheck s87H 34 [607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 608 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s87H 34 [607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 608) = true := by decide +kernel
private theorem s87C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 608 → False := by
  apply SevenHighGlobal.sharpSound C s87H _ 34 _ _ _ s87T
  exact cons (s88C C) (cons (s94C C) (cons (s98C C) empty))
private def s86H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s86T : SevenHighGlobal.sharpCheck s86H 28 [3571, 383, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 3572 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s86H 28 [3571, 383, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 3572) = true := by decide +kernel
private theorem s86C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [3571, 383, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 3572 → False := by
  apply SevenHighGlobal.sharpSound C s86H _ 28 _ _ _ s86T
  exact empty
private def s85H : List (List Nat × Nat) := [([3571, 383, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 3572), ([607, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 608), ([751, 127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 752)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s85T : SevenHighGlobal.sharpCheck s85H 35 [127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 128 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s85H 35 [127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 128) = true := by decide +kernel
private theorem s85C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 128 → False := by
  apply SevenHighGlobal.sharpSound C s85H _ 35 _ _ _ s85T
  exact cons (s86C C) (cons (s87C C) (cons (s99C C) empty))
private def s84H : List (List Nat × Nat) := [([127, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 128), ([383, 151, 103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 384)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s84T : SevenHighGlobal.sharpCheck s84H 36 [103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 104 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s84H 36 [103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 104) = true := by decide +kernel
private theorem s84C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 104 → False := by
  apply SevenHighGlobal.sharpSound C s84H _ 36 _ _ _ s84T
  exact cons (s85C C) (cons (s101C C) empty)
private def s83H : List (List Nat × Nat) := [([103, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 104), ([191, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 192), ([383, 151, 127, 61, 47, 43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 384)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s83T : SevenHighGlobal.sharpCheck s83H 46 [43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 44 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s83H 46 [43, 31, 19, 13, 11, 7, 5, 23, 137, 547] 44) = true := by decide +kernel
private theorem s83C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [43, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 44 → False := by
  apply SevenHighGlobal.sharpSound C s83H _ 46 _ _ _ s83T
  exact cons (s84C C) (cons (s103C C) (cons (s106C C) empty))
private def s82H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s82T : SevenHighGlobal.sharpCheck s82H 27 [823, 487, 383, 127, 103, 73, 61, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 824 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s82H 27 [823, 487, 383, 127, 103, 73, 61, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 824) = true := by decide +kernel
private theorem s82C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [823, 487, 383, 127, 103, 73, 61, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 824 → False := by
  apply SevenHighGlobal.sharpSound C s82H _ 27 _ _ _ s82T
  exact empty
private def s81H : List (List Nat × Nat) := [([823, 487, 383, 127, 103, 73, 61, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 824)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s81T : SevenHighGlobal.sharpCheck s81H 34 [383, 127, 103, 73, 61, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 384 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s81H 34 [383, 127, 103, 73, 61, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 384) = true := by decide +kernel
private theorem s81C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [383, 127, 103, 73, 61, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 384 → False := by
  apply SevenHighGlobal.sharpSound C s81H _ 34 _ _ _ s81T
  exact cons (s82C C) empty
private def s80H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s80T : SevenHighGlobal.sharpCheck s80H 28 [823, 191, 127, 103, 73, 61, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 824 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s80H 28 [823, 191, 127, 103, 73, 61, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 824) = true := by decide +kernel
private theorem s80C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [823, 191, 127, 103, 73, 61, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 824 → False := by
  apply SevenHighGlobal.sharpSound C s80H _ 28 _ _ _ s80T
  exact empty
private def s79H : List (List Nat × Nat) := [([823, 191, 127, 103, 73, 61, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 824)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s79T : SevenHighGlobal.sharpCheck s79H 29 [191, 127, 103, 73, 61, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 192 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s79H 29 [191, 127, 103, 73, 61, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 192) = true := by decide +kernel
private theorem s79C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [191, 127, 103, 73, 61, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 192 → False := by
  apply SevenHighGlobal.sharpSound C s79H _ 29 _ _ _ s79T
  exact cons (s80C C) empty
private def s78H : List (List Nat × Nat) := [([191, 127, 103, 73, 61, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 192), ([383, 127, 103, 73, 61, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 384)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s78T : SevenHighGlobal.sharpCheck s78H 38 [61, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 62 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s78H 38 [61, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 62) = true := by decide +kernel
private theorem s78C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [61, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 62 → False := by
  apply SevenHighGlobal.sharpSound C s78H _ 38 _ _ _ s78T
  exact cons (s79C C) (cons (s81C C) empty)
private def s77H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s77T : SevenHighGlobal.sharpCheck s77H 27 [823, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 824 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s77H 27 [823, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 824) = true := by decide +kernel
private theorem s77C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [823, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 824 → False := by
  apply SevenHighGlobal.sharpSound C s77H _ 27 _ _ _ s77T
  exact empty
private def s76H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s76T : SevenHighGlobal.sharpCheck s76H 28 [6143, 3967, 751, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 6144 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s76H 28 [6143, 3967, 751, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 6144) = true := by decide +kernel
private theorem s76C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [6143, 3967, 751, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 6144 → False := by
  apply SevenHighGlobal.sharpSound C s76H _ 28 _ _ _ s76T
  exact empty
private def s75H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s75T : SevenHighGlobal.sharpCheck s75H 25 [6143, 6007, 3967, 751, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 6144 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s75H 25 [6143, 6007, 3967, 751, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 6144) = true := by decide +kernel
private theorem s75C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [6143, 6007, 3967, 751, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 6144 → False := by
  apply SevenHighGlobal.sharpSound C s75H _ 25 _ _ _ s75T
  exact empty
private def s74H : List (List Nat × Nat) := [([6143, 6007, 3967, 751, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 6144), ([6143, 3967, 751, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 6144)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s74T : SevenHighGlobal.sharpCheck s74H 29 [3967, 751, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 3968 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s74H 29 [3967, 751, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 3968) = true := by decide +kernel
private theorem s74C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [3967, 751, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 3968 → False := by
  apply SevenHighGlobal.sharpSound C s74H _ 29 _ _ _ s74T
  exact cons (s75C C) (cons (s76C C) empty)
private def s73H : List (List Nat × Nat) := [([3967, 751, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 3968)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s73T : SevenHighGlobal.sharpCheck s73H 30 [751, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 752 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s73H 30 [751, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 752) = true := by decide +kernel
private theorem s73C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [751, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 752 → False := by
  apply SevenHighGlobal.sharpSound C s73H _ 30 _ _ _ s73T
  exact cons (s74C C) empty
private def s72H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s72T : SevenHighGlobal.sharpCheck s72H 24 [563, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 564 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s72H 24 [563, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 564) = true := by decide +kernel
private theorem s72C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [563, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 564 → False := by
  apply SevenHighGlobal.sharpSound C s72H _ 24 _ _ _ s72T
  exact empty
private def s71H : List (List Nat × Nat) := [([563, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 564), ([751, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 752), ([823, 127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 824)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s71T : SevenHighGlobal.sharpCheck s71H 31 [127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 128 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s71H 31 [127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 128) = true := by decide +kernel
private theorem s71C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 128 → False := by
  apply SevenHighGlobal.sharpSound C s71H _ 31 _ _ _ s71T
  exact cons (s72C C) (cons (s73C C) (cons (s77C C) empty))
private def s70H : List (List Nat × Nat) := [([127, 103, 73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 128)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s70T : SevenHighGlobal.sharpCheck s70H 33 [73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 74 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s70H 33 [73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 74) = true := by decide +kernel
private theorem s70C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 74 → False := by
  apply SevenHighGlobal.sharpSound C s70H _ 33 _ _ _ s70T
  exact cons (s71C C) empty
private def s69H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s69T : SevenHighGlobal.sharpCheck s69H 34 [127, 61, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 128 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s69H 34 [127, 61, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 128) = true := by decide +kernel
private theorem s69C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [127, 61, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 128 → False := by
  apply SevenHighGlobal.sharpSound C s69H _ 34 _ _ _ s69T
  exact empty
private def s68H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s68T : SevenHighGlobal.sharpCheck s68H 31 [103, 61, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 104 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s68H 31 [103, 61, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 104) = true := by decide +kernel
private theorem s68C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [103, 61, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 104 → False := by
  apply SevenHighGlobal.sharpSound C s68H _ 31 _ _ _ s68T
  exact empty
private def s67H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s67T : SevenHighGlobal.sharpCheck s67H 23 [1951, 383, 73, 61, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1952 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s67H 23 [1951, 383, 73, 61, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1952) = true := by decide +kernel
private theorem s67C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [1951, 383, 73, 61, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 1952 → False := by
  apply SevenHighGlobal.sharpSound C s67H _ 23 _ _ _ s67T
  exact empty
private def s66H : List (List Nat × Nat) := [([1951, 383, 73, 61, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 1952)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s66T : SevenHighGlobal.sharpCheck s66H 24 [383, 73, 61, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 384 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s66H 24 [383, 73, 61, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 384) = true := by decide +kernel
private theorem s66C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [383, 73, 61, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 384 → False := by
  apply SevenHighGlobal.sharpSound C s66H _ 24 _ _ _ s66T
  exact cons (s67C C) empty
private def s65H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s65T : SevenHighGlobal.sharpCheck s65H 32 [3967, 3061, 1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 3968 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s65H 32 [3967, 3061, 1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 3968) = true := by decide +kernel
private theorem s65C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [3967, 3061, 1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 3968 → False := by
  apply SevenHighGlobal.sharpSound C s65H _ 32 _ _ _ s65T
  exact empty
private def s64H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s64T : SevenHighGlobal.sharpCheck s64H 27 [12241, 9343, 8191, 6121, 3061, 1663, 1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 12242 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s64H 27 [12241, 9343, 8191, 6121, 3061, 1663, 1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 12242) = true := by decide +kernel
private theorem s64C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [12241, 9343, 8191, 6121, 3061, 1663, 1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 12242 → False := by
  apply SevenHighGlobal.sharpSound C s64H _ 27 _ _ _ s64T
  exact empty
private def s63H : List (List Nat × Nat) := [([12241, 9343, 8191, 6121, 3061, 1663, 1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 12242)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s63T : SevenHighGlobal.sharpCheck s63H 30 [8191, 6121, 3061, 1663, 1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 8192 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s63H 30 [8191, 6121, 3061, 1663, 1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 8192) = true := by decide +kernel
private theorem s63C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [8191, 6121, 3061, 1663, 1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 8192 → False := by
  apply SevenHighGlobal.sharpSound C s63H _ 30 _ _ _ s63T
  exact cons (s64C C) empty
private def s62H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s62T : SevenHighGlobal.sharpCheck s62H 30 [5503, 3061, 1663, 1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 5504 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s62H 30 [5503, 3061, 1663, 1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 5504) = true := by decide +kernel
private theorem s62C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [5503, 3061, 1663, 1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 5504 → False := by
  apply SevenHighGlobal.sharpSound C s62H _ 30 _ _ _ s62T
  exact empty
private def s61H : List (List Nat × Nat) := [([5503, 3061, 1663, 1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 5504), ([8191, 6121, 3061, 1663, 1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 8192)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s61T : SevenHighGlobal.sharpCheck s61H 33 [1663, 1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1664 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s61H 33 [1663, 1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1664) = true := by decide +kernel
private theorem s61C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [1663, 1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 1664 → False := by
  apply SevenHighGlobal.sharpSound C s61H _ 33 _ _ _ s61T
  exact cons (s62C C) (cons (s63C C) empty)
private def s60H : List (List Nat × Nat) := [([1663, 1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 1664), ([3967, 3061, 1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 3968)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s60T : SevenHighGlobal.sharpCheck s60H 34 [1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1532 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s60H 34 [1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1532) = true := by decide +kernel
private theorem s60C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 1532 → False := by
  apply SevenHighGlobal.sharpSound C s60H _ 34 _ _ _ s60T
  exact cons (s61C C) (cons (s65C C) empty)
private def s59H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s59T : SevenHighGlobal.sharpCheck s59H 30 [991, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 992 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s59H 30 [991, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 992) = true := by decide +kernel
private theorem s59C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [991, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 992 → False := by
  apply SevenHighGlobal.sharpSound C s59H _ 30 _ _ _ s59T
  exact empty
private def s58H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s58T : SevenHighGlobal.sharpCheck s58H 25 [1663, 257, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1664 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s58H 25 [1663, 257, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1664) = true := by decide +kernel
private theorem s58C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [1663, 257, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 1664 → False := by
  apply SevenHighGlobal.sharpSound C s58H _ 25 _ _ _ s58T
  exact empty
private def s57H : List (List Nat × Nat) := [([1663, 257, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 1664)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s57T : SevenHighGlobal.sharpCheck s57H 26 [257, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 258 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s57H 26 [257, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 258) = true := by decide +kernel
private theorem s57C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [257, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 258 → False := by
  apply SevenHighGlobal.sharpSound C s57H _ 26 _ _ _ s57T
  exact cons (s58C C) empty
private def s56H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s56T : SevenHighGlobal.sharpCheck s56H 30 [257, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 258 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s56H 30 [257, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 258) = true := by decide +kernel
private theorem s56C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [257, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 258 → False := by
  apply SevenHighGlobal.sharpSound C s56H _ 30 _ _ _ s56T
  exact empty
private def s55H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s55T : SevenHighGlobal.sharpCheck s55H 20 [26161, 16381, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 26162 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s55H 20 [26161, 16381, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 26162) = true := by decide +kernel
private theorem s55C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [26161, 16381, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 26162 → False := by
  apply SevenHighGlobal.sharpSound C s55H _ 20 _ _ _ s55T
  exact empty
private def s54H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s54T : SevenHighGlobal.sharpCheck s54H 20 [18541, 16381, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 18542 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s54H 20 [18541, 16381, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 18542) = true := by decide +kernel
private theorem s54C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [18541, 16381, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 18542 → False := by
  apply SevenHighGlobal.sharpSound C s54H _ 20 _ _ _ s54T
  exact empty
private def s53H : List (List Nat × Nat) := [([18541, 16381, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 18542), ([26161, 16381, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 26162)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s53T : SevenHighGlobal.sharpCheck s53H 24 [16381, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 16382 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s53H 24 [16381, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 16382) = true := by decide +kernel
private theorem s53C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [16381, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 16382 → False := by
  apply SevenHighGlobal.sharpSound C s53H _ 24 _ _ _ s53T
  exact cons (s54C C) (cons (s55C C) empty)
private def s52H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s52T : SevenHighGlobal.sharpCheck s52H 25 [33023, 13183, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 33024 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s52H 25 [33023, 13183, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 33024) = true := by decide +kernel
private theorem s52C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [33023, 13183, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 33024 → False := by
  apply SevenHighGlobal.sharpSound C s52H _ 25 _ _ _ s52T
  exact empty
private def s51H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s51T : SevenHighGlobal.sharpCheck s51H 22 [28031, 13183, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 28032 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s51H 22 [28031, 13183, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 28032) = true := by decide +kernel
private theorem s51C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [28031, 13183, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 28032 → False := by
  apply SevenHighGlobal.sharpSound C s51H _ 22 _ _ _ s51T
  exact empty
private def s50H : List (List Nat × Nat) := [([28031, 13183, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 28032), ([33023, 13183, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 33024)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s50T : SevenHighGlobal.sharpCheck s50H 26 [13183, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 13184 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s50H 26 [13183, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 13184) = true := by decide +kernel
private theorem s50C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [13183, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 13184 → False := by
  apply SevenHighGlobal.sharpSound C s50H _ 26 _ _ _ s50T
  exact cons (s51C C) (cons (s52C C) empty)
private def s49H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s49T : SevenHighGlobal.sharpCheck s49H 22 [10663, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 10664 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s49H 22 [10663, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 10664) = true := by decide +kernel
private theorem s49C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [10663, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 10664 → False := by
  apply SevenHighGlobal.sharpSound C s49H _ 22 _ _ _ s49T
  exact empty
private def s48H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s48T : SevenHighGlobal.sharpCheck s48H 25 [9887, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 9888 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s48H 25 [9887, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 9888) = true := by decide +kernel
private theorem s48C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [9887, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 9888 → False := by
  apply SevenHighGlobal.sharpSound C s48H _ 25 _ _ _ s48T
  exact empty
private def s47H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s47T : SevenHighGlobal.sharpCheck s47H 17 [507901, 262111, 253951, 131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 507902 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s47H 17 [507901, 262111, 253951, 131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 507902) = true := by decide +kernel
private theorem s47C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [507901, 262111, 253951, 131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 507902 → False := by
  apply SevenHighGlobal.sharpSound C s47H _ 17 _ _ _ s47T
  exact empty
private def s46H : List (List Nat × Nat) := [([507901, 262111, 253951, 131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 507902)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s46T : SevenHighGlobal.sharpCheck s46H 21 [262111, 253951, 131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 262112 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s46H 21 [262111, 253951, 131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 262112) = true := by decide +kernel
private theorem s46C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [262111, 253951, 131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 262112 → False := by
  apply SevenHighGlobal.sharpSound C s46H _ 21 _ _ _ s46T
  exact cons (s47C C) empty
private def s45H : List (List Nat × Nat) := [([262111, 253951, 131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 262112)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s45T : SevenHighGlobal.sharpCheck s45H 25 [253951, 131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 253952 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s45H 25 [253951, 131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 253952) = true := by decide +kernel
private theorem s45C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [253951, 131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 253952 → False := by
  apply SevenHighGlobal.sharpSound C s45H _ 25 _ _ _ s45T
  exact cons (s46C C) empty
private def s44H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s44T : SevenHighGlobal.sharpCheck s44H 20 [210943, 131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 210944 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s44H 20 [210943, 131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 210944) = true := by decide +kernel
private theorem s44C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [210943, 131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 210944 → False := by
  apply SevenHighGlobal.sharpSound C s44H _ 20 _ _ _ s44T
  exact empty
private def s43H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s43T : SevenHighGlobal.sharpCheck s43H 21 [196583, 131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 196584 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s43H 21 [196583, 131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 196584) = true := by decide +kernel
private theorem s43C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [196583, 131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 196584 → False := by
  apply SevenHighGlobal.sharpSound C s43H _ 21 _ _ _ s43T
  exact empty
private def s42H : List (List Nat × Nat) := [([196583, 131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 196584), ([210943, 131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 210944), ([253951, 131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 253952)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s42T : SevenHighGlobal.sharpCheck s42H 26 [131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 131072 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s42H 26 [131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 131072) = true := by decide +kernel
private theorem s42C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 131072 → False := by
  apply SevenHighGlobal.sharpSound C s42H _ 26 _ _ _ s42T
  exact cons (s43C C) (cons (s44C C) (cons (s45C C) empty))
private def s41H : List (List Nat × Nat) := [([131071, 9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 131072)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s41T : SevenHighGlobal.sharpCheck s41H 27 [9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 9344 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s41H 27 [9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 9344) = true := by decide +kernel
private theorem s41C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 9344 → False := by
  apply SevenHighGlobal.sharpSound C s41H _ 27 _ _ _ s41T
  exact cons (s42C C) empty
private def s40H : List (List Nat × Nat) := [([9343, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 9344), ([9887, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 9888), ([10663, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 10664), ([13183, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 13184), ([16381, 8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 16382)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s40T : SevenHighGlobal.sharpCheck s40H 28 [8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 8192 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s40H 28 [8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 8192) = true := by decide +kernel
private theorem s40C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 8192 → False := by
  apply SevenHighGlobal.sharpSound C s40H _ 28 _ _ _ s40T
  exact cons (s41C C) (cons (s48C C) (cons (s49C C) (cons (s50C C) (cons (s53C C) empty))))
private def s39H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s39T : SevenHighGlobal.sharpCheck s39H 20 [6143, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 6144 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s39H 20 [6143, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 6144) = true := by decide +kernel
private theorem s39C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [6143, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 6144 → False := by
  apply SevenHighGlobal.sharpSound C s39H _ 20 _ _ _ s39T
  exact empty
private def s38H : List (List Nat × Nat) := [([6143, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 6144), ([8191, 127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 8192)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s38T : SevenHighGlobal.sharpCheck s38H 29 [127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 128 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s38H 29 [127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 128) = true := by decide +kernel
private theorem s38C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 128 → False := by
  apply SevenHighGlobal.sharpSound C s38H _ 29 _ _ _ s38T
  exact cons (s39C C) (cons (s40C C) empty)
private def s37H : List (List Nat × Nat) := [([127, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 128), ([257, 103, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 258), ([257, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 258), ([991, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 992), ([1531, 383, 191, 127, 73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 1532)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s37T : SevenHighGlobal.sharpCheck s37H 38 [73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 74 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s37H 38 [73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 74) = true := by decide +kernel
private theorem s37C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 74 → False := by
  apply SevenHighGlobal.sharpSound C s37H _ 38 _ _ _ s37T
  exact cons (s38C C) (cons (s56C C) (cons (s57C C) (cons (s59C C) (cons (s60C C) empty))))
private def s36H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s36T : SevenHighGlobal.sharpCheck s36H 33 [1531, 487, 383, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1532 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s36H 33 [1531, 487, 383, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1532) = true := by decide +kernel
private theorem s36C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [1531, 487, 383, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 1532 → False := by
  apply SevenHighGlobal.sharpSound C s36H _ 33 _ _ _ s36T
  exact empty
private def s35H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s35T : SevenHighGlobal.sharpCheck s35H 31 [1523, 487, 383, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1524 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s35H 31 [1523, 487, 383, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1524) = true := by decide +kernel
private theorem s35C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [1523, 487, 383, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 1524 → False := by
  apply SevenHighGlobal.sharpSound C s35H _ 31 _ _ _ s35T
  exact empty
private def s34H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s34T : SevenHighGlobal.sharpCheck s34H 27 [887, 487, 383, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 888 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s34H 27 [887, 487, 383, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 888) = true := by decide +kernel
private theorem s34C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [887, 487, 383, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 888 → False := by
  apply SevenHighGlobal.sharpSound C s34H _ 27 _ _ _ s34T
  exact empty
private def s33H : List (List Nat × Nat) := [([887, 487, 383, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 888), ([1523, 487, 383, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 1524), ([1531, 487, 383, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 1532)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s33T : SevenHighGlobal.sharpCheck s33H 35 [487, 383, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 488 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s33H 35 [487, 383, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 488) = true := by decide +kernel
private theorem s33C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [487, 383, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 488 → False := by
  apply SevenHighGlobal.sharpSound C s33H _ 35 _ _ _ s33T
  exact cons (s34C C) (cons (s35C C) (cons (s36C C) empty))
private def s32H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s32T : SevenHighGlobal.sharpCheck s32H 26 [383, 257, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 384 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s32H 26 [383, 257, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 384) = true := by decide +kernel
private theorem s32C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [383, 257, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 384 → False := by
  apply SevenHighGlobal.sharpSound C s32H _ 26 _ _ _ s32T
  exact empty
private def s31H : List (List Nat × Nat) := [([383, 257, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 384)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s31T : SevenHighGlobal.sharpCheck s31H 29 [257, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 258 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s31H 29 [257, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 258) = true := by decide +kernel
private theorem s31C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [257, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 258 → False := by
  apply SevenHighGlobal.sharpSound C s31H _ 29 _ _ _ s31T
  exact cons (s32C C) empty
private def s30H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s30T : SevenHighGlobal.sharpCheck s30H 26 [191, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 192 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s30H 26 [191, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 192) = true := by decide +kernel
private theorem s30C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [191, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 192 → False := by
  apply SevenHighGlobal.sharpSound C s30H _ 26 _ _ _ s30T
  exact empty
private def s29H : List (List Nat × Nat) := [([191, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 192), ([257, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 258), ([487, 383, 127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 488)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s29T : SevenHighGlobal.sharpCheck s29H 37 [127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 128 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s29H 37 [127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 128) = true := by decide +kernel
private theorem s29C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 128 → False := by
  apply SevenHighGlobal.sharpSound C s29H _ 37 _ _ _ s29T
  exact cons (s30C C) (cons (s31C C) (cons (s33C C) empty))
private def s28H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s28T : SevenHighGlobal.sharpCheck s28H 27 [5503, 3061, 1531, 823, 383, 103, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 5504 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s28H 27 [5503, 3061, 1531, 823, 383, 103, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 5504) = true := by decide +kernel
private theorem s28C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [5503, 3061, 1531, 823, 383, 103, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 5504 → False := by
  apply SevenHighGlobal.sharpSound C s28H _ 27 _ _ _ s28T
  exact empty
private def s27H : List (List Nat × Nat) := [([5503, 3061, 1531, 823, 383, 103, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 5504)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s27T : SevenHighGlobal.sharpCheck s27H 30 [3061, 1531, 823, 383, 103, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 3062 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s27H 30 [3061, 1531, 823, 383, 103, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 3062) = true := by decide +kernel
private theorem s27C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [3061, 1531, 823, 383, 103, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 3062 → False := by
  apply SevenHighGlobal.sharpSound C s27H _ 30 _ _ _ s27T
  exact cons (s28C C) empty
private def s26H : List (List Nat × Nat) := [([3061, 1531, 823, 383, 103, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 3062)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s26T : SevenHighGlobal.sharpCheck s26H 32 [823, 383, 103, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 824 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s26H 32 [823, 383, 103, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 824) = true := by decide +kernel
private theorem s26C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [823, 383, 103, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 824 → False := by
  apply SevenHighGlobal.sharpSound C s26H _ 32 _ _ _ s26T
  exact cons (s27C C) empty
private def s25H : List (List Nat × Nat) := [([823, 383, 103, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 824)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s25T : SevenHighGlobal.sharpCheck s25H 33 [383, 103, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 384 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s25H 33 [383, 103, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 384) = true := by decide +kernel
private theorem s25C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [383, 103, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 384 → False := by
  apply SevenHighGlobal.sharpSound C s25H _ 33 _ _ _ s25T
  exact cons (s26C C) empty
private def s24H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s24T : SevenHighGlobal.sharpCheck s24H 26 [1663, 73, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1664 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s24H 26 [1663, 73, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1664) = true := by decide +kernel
private theorem s24C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [1663, 73, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 1664 → False := by
  apply SevenHighGlobal.sharpSound C s24H _ 26 _ _ _ s24T
  exact empty
private def s23H : List (List Nat × Nat) := [([1663, 73, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 1664), ([383, 103, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 384), ([127, 61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 128)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s23T : SevenHighGlobal.sharpCheck s23H 38 [61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 62 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s23H 38 [61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 62) = true := by decide +kernel
private theorem s23C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 62 → False := by
  apply SevenHighGlobal.sharpSound C s23H _ 38 _ _ _ s23T
  exact cons (s24C C) (cons (s25C C) (cons (s29C C) empty))
private def s22H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s22T : SevenHighGlobal.sharpCheck s22H 28 [3967, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 3968 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s22H 28 [3967, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 3968) = true := by decide +kernel
private theorem s22C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [3967, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 3968 → False := by
  apply SevenHighGlobal.sharpSound C s22H _ 28 _ _ _ s22T
  exact empty
private def s21H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s21T : SevenHighGlobal.sharpCheck s21H 27 [3301, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 3302 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s21H 27 [3301, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 3302) = true := by decide +kernel
private theorem s21C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [3301, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 3302 → False := by
  apply SevenHighGlobal.sharpSound C s21H _ 27 _ _ _ s21T
  exact empty
private def s20H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s20T : SevenHighGlobal.sharpCheck s20H 30 [3181, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 3182 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s20H 30 [3181, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 3182) = true := by decide +kernel
private theorem s20C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [3181, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 3182 → False := by
  apply SevenHighGlobal.sharpSound C s20H _ 30 _ _ _ s20T
  exact empty
private def s19H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s19T : SevenHighGlobal.sharpCheck s19H 28 [6007, 1663, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 6008 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s19H 28 [6007, 1663, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 6008) = true := by decide +kernel
private theorem s19C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [6007, 1663, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 6008 → False := by
  apply SevenHighGlobal.sharpSound C s19H _ 28 _ _ _ s19T
  exact empty
private def s18H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s18T : SevenHighGlobal.sharpCheck s18H 29 [5503, 1663, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 5504 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s18H 29 [5503, 1663, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 5504) = true := by decide +kernel
private theorem s18C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [5503, 1663, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 5504 → False := by
  apply SevenHighGlobal.sharpSound C s18H _ 29 _ _ _ s18T
  exact empty
private def s17H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s17T : SevenHighGlobal.sharpCheck s17H 20 [262111, 131071, 63463, 8191, 7933, 3967, 1663, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 262112 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s17H 20 [262111, 131071, 63463, 8191, 7933, 3967, 1663, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 262112) = true := by decide +kernel
private theorem s17C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [262111, 131071, 63463, 8191, 7933, 3967, 1663, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 262112 → False := by
  apply SevenHighGlobal.sharpSound C s17H _ 20 _ _ _ s17T
  exact empty
private def s16H : List (List Nat × Nat) := [([262111, 131071, 63463, 8191, 7933, 3967, 1663, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 262112)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s16T : SevenHighGlobal.sharpCheck s16H 25 [3967, 1663, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 3968 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s16H 25 [3967, 1663, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 3968) = true := by decide +kernel
private theorem s16C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [3967, 1663, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 3968 → False := by
  apply SevenHighGlobal.sharpSound C s16H _ 25 _ _ _ s16T
  exact cons (s17C C) empty
private def s15H : List (List Nat × Nat) := [([3967, 1663, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 3968), ([5503, 1663, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 5504), ([6007, 1663, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 6008)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s15T : SevenHighGlobal.sharpCheck s15H 30 [1663, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1664 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s15H 30 [1663, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1664) = true := by decide +kernel
private theorem s15C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [1663, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 1664 → False := by
  apply SevenHighGlobal.sharpSound C s15H _ 30 _ _ _ s15T
  exact cons (s16C C) (cons (s18C C) (cons (s19C C) empty))
private def s14H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s14T : SevenHighGlobal.sharpCheck s14H 29 [1523, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1524 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s14H 29 [1523, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1524) = true := by decide +kernel
private theorem s14C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [1523, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 1524 → False := by
  apply SevenHighGlobal.sharpSound C s14H _ 29 _ _ _ s14T
  exact empty
private def s13H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s13T : SevenHighGlobal.sharpCheck s13H 24 [1117, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1118 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s13H 24 [1117, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 1118) = true := by decide +kernel
private theorem s13C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [1117, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 1118 → False := by
  apply SevenHighGlobal.sharpSound C s13H _ 24 _ _ _ s13T
  exact empty
private def s12H : List (List Nat × Nat) := [([1117, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 1118), ([1523, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 1524), ([1663, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 1664), ([3181, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 3182), ([3301, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 3302), ([3967, 751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 3968)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s12T : SevenHighGlobal.sharpCheck s12H 31 [751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 752 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s12H 31 [751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 752) = true := by decide +kernel
private theorem s12C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 752 → False := by
  apply SevenHighGlobal.sharpSound C s12H _ 31 _ _ _ s12T
  exact cons (s13C C) (cons (s14C C) (cons (s15C C) (cons (s20C C) (cons (s21C C) (cons (s22C C) empty)))))
private def s11H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s11T : SevenHighGlobal.sharpCheck s11H 24 [743, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 744 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s11H 24 [743, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 744) = true := by decide +kernel
private theorem s11C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [743, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 744 → False := by
  apply SevenHighGlobal.sharpSound C s11H _ 24 _ _ _ s11T
  exact empty
private def s10H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s10T : SevenHighGlobal.sharpCheck s10H 24 [3967, 563, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 3968 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s10H 24 [3967, 563, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 3968) = true := by decide +kernel
private theorem s10C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [3967, 563, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 3968 → False := by
  apply SevenHighGlobal.sharpSound C s10H _ 24 _ _ _ s10T
  exact empty
private def s9H : List (List Nat × Nat) := [([3967, 563, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 3968)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s9T : SevenHighGlobal.sharpCheck s9H 25 [563, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 564 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s9H 25 [563, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 564) = true := by decide +kernel
private theorem s9C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [563, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 564 → False := by
  apply SevenHighGlobal.sharpSound C s9H _ 25 _ _ _ s9T
  exact cons (s10C C) empty
private def s8H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s8T : SevenHighGlobal.sharpCheck s8H 22 [5503, 3967, 103, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 5504 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s8H 22 [5503, 3967, 103, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 5504) = true := by decide +kernel
private theorem s8C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [5503, 3967, 103, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 5504 → False := by
  apply SevenHighGlobal.sharpSound C s8H _ 22 _ _ _ s8T
  exact empty
private def s7H : List (List Nat × Nat) := [([5503, 3967, 103, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 5504)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s7T : SevenHighGlobal.sharpCheck s7H 24 [103, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 104 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s7H 24 [103, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 104) = true := by decide +kernel
private theorem s7C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [103, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 104 → False := by
  apply SevenHighGlobal.sharpSound C s7H _ 24 _ _ _ s7T
  exact cons (s8C C) empty
private def s6H : List (List Nat × Nat) := [([103, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 104), ([563, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 564), ([743, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 744), ([751, 127, 47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 752)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s6T : SevenHighGlobal.sharpCheck s6H 33 [47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 48 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s6H 33 [47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] 48) = true := by decide +kernel
private theorem s6C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547] [3] 48 → False := by
  apply SevenHighGlobal.sharpSound C s6H _ 33 _ _ _ s6T
  exact cons (s7C C) (cons (s9C C) (cons (s11C C) (cons (s12C C) empty)))
private def s5H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s5T : SevenHighGlobal.sharpCheck s5H 28 [79, 61, 43, 31, 17, 13, 11, 7, 5, 23, 137, 547] 80 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s5H 28 [79, 61, 43, 31, 17, 13, 11, 7, 5, 23, 137, 547] 80) = true := by decide +kernel
private theorem s5C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [79, 61, 43, 31, 17, 13, 11, 7, 5, 23, 137, 547] [3] 80 → False := by
  apply SevenHighGlobal.sharpSound C s5H _ 28 _ _ _ s5T
  exact empty
private def s4H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s4T : SevenHighGlobal.sharpCheck s4H 29 [103, 67, 61, 43, 31, 17, 13, 11, 7, 5, 23, 137, 547] 104 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s4H 29 [103, 67, 61, 43, 31, 17, 13, 11, 7, 5, 23, 137, 547] 104) = true := by decide +kernel
private theorem s4C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [103, 67, 61, 43, 31, 17, 13, 11, 7, 5, 23, 137, 547] [3] 104 → False := by
  apply SevenHighGlobal.sharpSound C s4H _ 29 _ _ _ s4T
  exact empty
private def s3H : List (List Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s3T : SevenHighGlobal.sharpCheck s3H 28 [103, 31, 19, 17, 13, 11, 7, 5, 23, 137, 547] 104 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s3H 28 [103, 31, 19, 17, 13, 11, 7, 5, 23, 137, 547] 104) = true := by decide +kernel
private theorem s3C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [103, 31, 19, 17, 13, 11, 7, 5, 23, 137, 547] [3] 104 → False := by
  apply SevenHighGlobal.sharpSound C s3H _ 28 _ _ _ s3T
  exact empty
private def s2H : List (List Nat × Nat) := [([103, 31, 19, 17, 13, 11, 7, 5, 23, 137, 547], 104)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s2T : SevenHighGlobal.sharpCheck s2H 29 [31, 19, 17, 13, 11, 7, 5, 23, 137, 547] 32 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s2H 29 [31, 19, 17, 13, 11, 7, 5, 23, 137, 547] 32) = true := by decide +kernel
private theorem s2C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [31, 19, 17, 13, 11, 7, 5, 23, 137, 547] [3] 32 → False := by
  apply SevenHighGlobal.sharpSound C s2H _ 29 _ _ _ s2T
  exact cons (s3C C) empty
private def s1H : List (List Nat × Nat) := [([31, 19, 17, 13, 11, 7, 5, 23, 137, 547], 32), ([103, 67, 61, 43, 31, 17, 13, 11, 7, 5, 23, 137, 547], 104), ([79, 61, 43, 31, 17, 13, 11, 7, 5, 23, 137, 547], 80)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s1T : SevenHighGlobal.sharpCheck s1H 35 [17, 13, 11, 7, 5, 23, 137, 547] 18 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s1H 35 [17, 13, 11, 7, 5, 23, 137, 547] 18) = true := by decide +kernel
private theorem s1C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [17, 13, 11, 7, 5, 23, 137, 547] [3] 18 → False := by
  apply SevenHighGlobal.sharpSound C s1H _ 35 _ _ _ s1T
  exact cons (s2C C) (cons (s4C C) (cons (s5C C) empty))
private def s0H : List (List Nat × Nat) := [([17, 13, 11, 7, 5, 23, 137, 547], 18), ([47, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 48), ([61, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 62), ([73, 43, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 74), ([383, 73, 61, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 384), ([103, 61, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 104), ([127, 61, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 128), ([73, 47, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 74), ([61, 37, 31, 19, 13, 11, 7, 5, 23, 137, 547], 62), ([43, 31, 19, 13, 11, 7, 5, 23, 137, 547], 44)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem s0T : SevenHighGlobal.sharpCheck s0H 53 [23, 137, 547] 3 (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 s0H 53 [23, 137, 547] 3) = true := by decide +kernel
private theorem s0C {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [23, 137, 547] [3] 3 → False := by
  apply SevenHighGlobal.sharpSound C s0H _ 53 _ _ _ s0T
  exact cons (s1C C) (cons (s6C C) (cons (s23C C) (cons (s37C C) (cons (s66C C) (cons (s68C C) (cons (s69C C) (cons (s70C C) (cons (s78C C) (cons (s83C C) empty)))))))))
theorem initial {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [23,137,547] [3] 3 → False := s0C C
end W99.HighParts
