import W844AllEndpoints
import W844LocalWindows
import W844Lower94
import W844Lower590
import W844Lower10425

/-! All 82 absolute counts at the registered residual indices. The relative
counts come from the original public WindowRanks certificate. The three early
anchor proofs are preserved under their original namespaces. The final five
absolute counts are the W844 computations. -/

namespace W844AllNumericalRanks

def allCounts : List (Nat × Nat) := [
   (94085731, 5439846), (94085833, 5439853), (94085867, 5439855), (94086479, 5439889), 
   (94086547, 5439895), (94086649, 5439900), (94086683, 5439905), (94087771, 5439964), 
   (94088587, 5440021), (94088927, 5440044), (94089029, 5440052), (94089131, 5440055), 
   (94089199, 5440060), (94089607, 5440081), (94090151, 5440109), (94090253, 5440117), 
   (94090559, 5440135), (94090627, 5440139), (94091069, 5440163), (590237761, 30841326), 
   (590238217, 30841349), (590238749, 30841378), (590238863, 30841385), (590239129, 30841404), 
   (590239319, 30841416), (590240041, 30841448), (590240269, 30841457), (10425579253, 473516370), 
   (10425579473, 473516386), (10425579539, 473516389), (10425579781, 473516399), (10425579803, 473516401), 
   (10425579869, 473516404), (10425580177, 473516419), (10425580397, 473516430), (10425580441, 473516433), 
   (10425580859, 473516445), (10425580969, 473516451), (10425581123, 473516461), (10425581321, 473516472), 
   (10425581497, 473516476), (10425581849, 473516490), (10425582487, 473516517), (10425582509, 473516519), 
   (10425582641, 473516525), (10425582949, 473516542), (10425582971, 473516544), (10425583213, 473516551), 
   (28006150079, 1217243858), (204778727327, 8190661670), (204778727627, 8190661682), (204778727677, 8190661685), 
   (204778727977, 8190661698), (204778728127, 8190661704), (204778728577, 8190661721), (204778728677, 8190661726), 
   (204778729427, 8190661753), (555157672301, 21351698638), (555157672717, 21351698656), (555157673003, 21351698664), 
   (555157673159, 21351698672), (555157673237, 21351698674), (555157673263, 21351698675), (11092009835083, 382482495196), 
   (11092009835779, 382482495226), (11092009837229, 382482495281), (11092009837577, 382482495294), (11092009838389, 382482495325), 
   (11092009838737, 382482495336), (11092009839259, 382482495349), (11092009839433, 382482495356), (11092009840651, 382482495403), 
   (11092009841347, 382482495432), (11092009842449, 382482495471), (11092009842971, 382482495486), (11092009843087, 382482495490), 
   (11092009843609, 382482495507), (11092009845407, 382482495555), (30110134441897, 1003670521508), (30110134442137, 1003670521520), 
   (30110134442287, 1003670521524), (30110134442767, 1003670521543)]

def encoded : List Nat := [
   174075153, 174075345, 174075409, 174076561, 174076689, 174076881, 
   174076945, 174078993, 174080529, 174081169, 174081361, 174081553, 
   174081681, 174082449, 174083473, 174083665, 174084241, 174084369, 
   174085201, 986922323, 986923091, 986923987, 986924179, 986924627, 
   986924947, 986926163, 986926547, 15152523830, 15152524150, 15152524246, 
   15152524598, 15152524630, 15152524726, 15152525174, 15152525494, 15152525558, 
   15152526166, 15152526326, 15152526550, 15152526838, 15152527094, 15152527606, 
   15152528534, 15152528566, 15152528758, 15152529206, 15152529238, 15152529590, 
   38951803543, 262101173401, 262101173785, 262101173849, 262101174233, 262101174425, 
   262101175001, 262101175129, 262101176089, 683254356346, 683254356858, 683254357210, 
   683254357402, 683254357498, 683254357530, 12239439846429, 12239439847197, 12239439848797, 
   12239439849181, 12239439850077, 12239439850461, 12239439851037, 12239439851229, 12239439852573, 
   12239439853341, 12239439854557, 12239439855133, 12239439855261, 12239439855837, 12239439857821, 
   32117456688510, 32117456688766, 32117456688926, 32117456689438]

def finalFour : List (Nat × Nat) := [
   (30110134441897, 1003670521508), (30110134442137, 1003670521520), (30110134442287, 1003670521524), (30110134442767, 1003670521543)]

def Correct (xs : List (Nat × Nat)) : Prop :=
  ∀ t ∈ xs, Nat.primeCounting t.1 = t.2

private theorem nilRows : Correct [] := by
  intro t h
  cases h

private theorem addRow {q a d c : Nat} {xs : List (Nat × Nat)}
    (offset : Nat.primeCounting q = Nat.primeCounting a + d)
    (anchor : Nat.primeCounting a = c) (tail : Correct xs) :
    Correct ((q, c + d) :: xs) := by
  intro t member
  rcases List.mem_cons.mp member with rfl | later
  · exact offset.trans (congrArg (fun n => n + d) anchor)
  · exact tail t later

theorem counts_final : Correct finalFour := by
  obtain ⟨_, _, _, _, a30⟩ := W844AllEndpoints.exact_counts
  exact addRow W844LocalWindows.WindowRanks.a30110134441897 a30 <|
    addRow W844LocalWindows.WindowRanks.a30110134442137 a30 <|
    addRow W844LocalWindows.WindowRanks.a30110134442287 a30 <|
    addRow W844LocalWindows.WindowRanks.a30110134442767 a30 <|
    nilRows

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem counts : Correct allCounts := by
  have a17 : Nat.primeCounting 94085731 = 5439846 := W844Lower94.RankWheel94.first_anchor
  have a19 : Nat.primeCounting 590237761 = 30841326 := W844Lower590.CompactRank590Wheel.exact_count
  have a22 : Nat.primeCounting 10425579253 = 473516370 := W844Lower10425.CompactRank10425Wheel.exact_count
  obtain ⟨a23, a25, a26, a29, a30⟩ := W844AllEndpoints.exact_counts
  exact addRow W844LocalWindows.WindowRanks.a94085731 a17 <|
    addRow W844LocalWindows.WindowRanks.a94085833 a17 <|
    addRow W844LocalWindows.WindowRanks.a94085867 a17 <|
    addRow W844LocalWindows.WindowRanks.a94086479 a17 <|
    addRow W844LocalWindows.WindowRanks.a94086547 a17 <|
    addRow W844LocalWindows.WindowRanks.a94086649 a17 <|
    addRow W844LocalWindows.WindowRanks.a94086683 a17 <|
    addRow W844LocalWindows.WindowRanks.a94087771 a17 <|
    addRow W844LocalWindows.WindowRanks.a94088587 a17 <|
    addRow W844LocalWindows.WindowRanks.a94088927 a17 <|
    addRow W844LocalWindows.WindowRanks.a94089029 a17 <|
    addRow W844LocalWindows.WindowRanks.a94089131 a17 <|
    addRow W844LocalWindows.WindowRanks.a94089199 a17 <|
    addRow W844LocalWindows.WindowRanks.a94089607 a17 <|
    addRow W844LocalWindows.WindowRanks.a94090151 a17 <|
    addRow W844LocalWindows.WindowRanks.a94090253 a17 <|
    addRow W844LocalWindows.WindowRanks.a94090559 a17 <|
    addRow W844LocalWindows.WindowRanks.a94090627 a17 <|
    addRow W844LocalWindows.WindowRanks.a94091069 a17 <|
    addRow W844LocalWindows.WindowRanks.a590237761 a19 <|
    addRow W844LocalWindows.WindowRanks.a590238217 a19 <|
    addRow W844LocalWindows.WindowRanks.a590238749 a19 <|
    addRow W844LocalWindows.WindowRanks.a590238863 a19 <|
    addRow W844LocalWindows.WindowRanks.a590239129 a19 <|
    addRow W844LocalWindows.WindowRanks.a590239319 a19 <|
    addRow W844LocalWindows.WindowRanks.a590240041 a19 <|
    addRow W844LocalWindows.WindowRanks.a590240269 a19 <|
    addRow W844LocalWindows.WindowRanks.a10425579253 a22 <|
    addRow W844LocalWindows.WindowRanks.a10425579473 a22 <|
    addRow W844LocalWindows.WindowRanks.a10425579539 a22 <|
    addRow W844LocalWindows.WindowRanks.a10425579781 a22 <|
    addRow W844LocalWindows.WindowRanks.a10425579803 a22 <|
    addRow W844LocalWindows.WindowRanks.a10425579869 a22 <|
    addRow W844LocalWindows.WindowRanks.a10425580177 a22 <|
    addRow W844LocalWindows.WindowRanks.a10425580397 a22 <|
    addRow W844LocalWindows.WindowRanks.a10425580441 a22 <|
    addRow W844LocalWindows.WindowRanks.a10425580859 a22 <|
    addRow W844LocalWindows.WindowRanks.a10425580969 a22 <|
    addRow W844LocalWindows.WindowRanks.a10425581123 a22 <|
    addRow W844LocalWindows.WindowRanks.a10425581321 a22 <|
    addRow W844LocalWindows.WindowRanks.a10425581497 a22 <|
    addRow W844LocalWindows.WindowRanks.a10425581849 a22 <|
    addRow W844LocalWindows.WindowRanks.a10425582487 a22 <|
    addRow W844LocalWindows.WindowRanks.a10425582509 a22 <|
    addRow W844LocalWindows.WindowRanks.a10425582641 a22 <|
    addRow W844LocalWindows.WindowRanks.a10425582949 a22 <|
    addRow W844LocalWindows.WindowRanks.a10425582971 a22 <|
    addRow W844LocalWindows.WindowRanks.a10425583213 a22 <|
    addRow W844LocalWindows.WindowRanks.a28006150079 a23 <|
    addRow W844LocalWindows.WindowRanks.a204778727327 a25 <|
    addRow W844LocalWindows.WindowRanks.a204778727627 a25 <|
    addRow W844LocalWindows.WindowRanks.a204778727677 a25 <|
    addRow W844LocalWindows.WindowRanks.a204778727977 a25 <|
    addRow W844LocalWindows.WindowRanks.a204778728127 a25 <|
    addRow W844LocalWindows.WindowRanks.a204778728577 a25 <|
    addRow W844LocalWindows.WindowRanks.a204778728677 a25 <|
    addRow W844LocalWindows.WindowRanks.a204778729427 a25 <|
    addRow W844LocalWindows.WindowRanks.a555157672301 a26 <|
    addRow W844LocalWindows.WindowRanks.a555157672717 a26 <|
    addRow W844LocalWindows.WindowRanks.a555157673003 a26 <|
    addRow W844LocalWindows.WindowRanks.a555157673159 a26 <|
    addRow W844LocalWindows.WindowRanks.a555157673237 a26 <|
    addRow W844LocalWindows.WindowRanks.a555157673263 a26 <|
    addRow W844LocalWindows.WindowRanks.a11092009835083 a29 <|
    addRow W844LocalWindows.WindowRanks.a11092009835779 a29 <|
    addRow W844LocalWindows.WindowRanks.a11092009837229 a29 <|
    addRow W844LocalWindows.WindowRanks.a11092009837577 a29 <|
    addRow W844LocalWindows.WindowRanks.a11092009838389 a29 <|
    addRow W844LocalWindows.WindowRanks.a11092009838737 a29 <|
    addRow W844LocalWindows.WindowRanks.a11092009839259 a29 <|
    addRow W844LocalWindows.WindowRanks.a11092009839433 a29 <|
    addRow W844LocalWindows.WindowRanks.a11092009840651 a29 <|
    addRow W844LocalWindows.WindowRanks.a11092009841347 a29 <|
    addRow W844LocalWindows.WindowRanks.a11092009842449 a29 <|
    addRow W844LocalWindows.WindowRanks.a11092009842971 a29 <|
    addRow W844LocalWindows.WindowRanks.a11092009843087 a29 <|
    addRow W844LocalWindows.WindowRanks.a11092009843609 a29 <|
    addRow W844LocalWindows.WindowRanks.a11092009845407 a29 <|
    addRow W844LocalWindows.WindowRanks.a30110134441897 a30 <|
    addRow W844LocalWindows.WindowRanks.a30110134442137 a30 <|
    addRow W844LocalWindows.WindowRanks.a30110134442287 a30 <|
    addRow W844LocalWindows.WindowRanks.a30110134442767 a30 <|
    nilRows

theorem count_length : allCounts.length = 82 := by decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem arguments_match :
    encoded.map (fun e => (e % 32) * (e / 32 + 1322164) - 20868473) =
      allCounts.map Prod.fst := by decide

end W844AllNumericalRanks

#print axioms W844AllNumericalRanks.counts
#print axioms W844AllNumericalRanks.arguments_match
