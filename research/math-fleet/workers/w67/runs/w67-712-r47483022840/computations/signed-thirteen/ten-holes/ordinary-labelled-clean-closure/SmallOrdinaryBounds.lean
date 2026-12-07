prelude
import FleetHelpers.MarkedCoreEnvelope
import Init.Data.Nat.Bitwise.Lemmas

namespace FleetHelpers.SmallOrdinaryBounds

open FleetHelpers.MarkedCore
open FleetHelpers.MarkedCoreEnvelope

private theorem persistMask {a s x : Nat} (h : a &&& s = a) :
    a &&& (x ||| s) = a := by
  apply Nat.eq_of_testBit_eq
  intro i
  have b := congrArg (fun n : Nat => n.testBit i) h
  simp only [Nat.testBit_and, Nat.testBit_or] at b ⊢
  cases ha : a.testBit i <;> cases hs : s.testBit i <;> simp_all

private theorem containUnion {a b s : Nat} (ha : a &&& s = a) (hb : b &&& s = b) :
    (a ||| b) &&& s = (a ||| b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have aa := congrArg (fun n : Nat => n.testBit i) ha
  have bb := congrArg (fun n : Nat => n.testBit i) hb
  simp only [Nat.testBit_and, Nat.testBit_or] at aa bb ⊢
  cases hx : a.testBit i <;> cases hy : b.testBit i <;> cases hz : s.testBit i <;> simp_all

theorem selectionContains {p : Nat → Bool} {x : Nat} {xs : List Nat}
    (mem : x ∈ xs) (yes : p x = true) : x &&& pickMask p xs = x := by
  induction xs with
  | nil => cases mem
  | cons a xs ih =>
    rcases List.mem_cons.mp mem with same | rest
    · subst a
      simp only [pickMask, yes, if_true]
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_and, Nat.testBit_or]
      cases x.testBit i <;> simp
    · have prev := ih rest
      cases flag : p a with
      | false => simpa [pickMask, flag] using prev
      | true =>
        simp only [pickMask, flag, if_true]
        exact persistMask prev

def bit (x : Bool) : Nat := if x then 1 else 0

private theorem atMostThree (a b c d : Bool) (h : ¬(a=true ∧ b=true ∧ c=true ∧ d=true)) :
    bit a+bit b+bit c+bit d ≤ 3 := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [bit] at *

private theorem fourConstraint (p : Nat → Bool) (xs : List Nat) (a b c d : Nat)
    (ma : a∈xs) (mb : b∈xs) (mc : c∈xs) (md : d∈xs)
    (safe : ((a ||| b ||| c ||| d) &&& pickMask p xs) != (a ||| b ||| c ||| d)) :
    bit (p a)+bit (p b)+bit (p c)+bit (p d) ≤ 3 := by
  apply atMostThree
  intro allPresent
  obtain ⟨pa,pb,pc,pd⟩ := allPresent
  have eq := containUnion (containUnion (containUnion (selectionContains ma pa)
    (selectionContains mb pb)) (selectionContains mc pc)) (selectionContains md pd)
  simp [eq] at safe

private theorem half15 (x : Nat) (double : x+x≤15) : x≤7 := by omega
private theorem third42 (x : Nat) (triple : x+(x+x)≤42) : x≤14 := by omega

private theorem fiveNumbers (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Nat)
    (k0 : (((x0 + x1) + x2) + x3)≤3)
    (k1 : (((x0 + x4) + x5) + x6)≤3)
    (k2 : (((x1 + x4) + x7) + x8)≤3)
    (k3 : (((x2 + x5) + x7) + x9)≤3)
    (k4 : (((x3 + x6) + x8) + x9)≤3) : (x0 + (x1 + (x2 + (x3 + (x4 + (x5 + (x6 + (x7 + (x8 + (x9 + 0))))))))))≤7 := by
  have joined := Nat.add_le_add k0 (Nat.add_le_add k1 (Nat.add_le_add k2 (Nat.add_le_add k3 (k4))))
  have eq : ((((x0 + x1) + x2) + x3)+((((x0 + x4) + x5) + x6)+((((x1 + x4) + x7) + x8)+((((x2 + x5) + x7) + x9)+(((x3 + x6) + x8) + x9)))))=(x0 + (x1 + (x2 + (x3 + (x4 + (x5 + (x6 + (x7 + (x8 + (x9 + 0))))))))))+(x0 + (x1 + (x2 + (x3 + (x4 + (x5 + (x6 + (x7 + (x8 + (x9 + 0)))))))))) := by
    simp only [Nat.add_zero] <;> ac_rfl
  rw [eq] at joined
  exact half15 _ joined

private theorem sixNumbers (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 : Nat)
    (k0 : (x3 + (x6 + (x8 + (x9 + (x12 + (x14 + (x15 + (x17 + (x18 + (x19 + 0))))))))))≤7)
    (k1 : (x2 + (x5 + (x7 + (x9 + (x11 + (x13 + (x15 + (x16 + (x18 + (x19 + 0))))))))))≤7)
    (k2 : (x1 + (x4 + (x7 + (x8 + (x10 + (x13 + (x14 + (x16 + (x17 + (x19 + 0))))))))))≤7)
    (k3 : (x0 + (x4 + (x5 + (x6 + (x10 + (x11 + (x12 + (x16 + (x17 + (x18 + 0))))))))))≤7)
    (k4 : (x0 + (x1 + (x2 + (x3 + (x10 + (x11 + (x12 + (x13 + (x14 + (x15 + 0))))))))))≤7)
    (k5 : (x0 + (x1 + (x2 + (x3 + (x4 + (x5 + (x6 + (x7 + (x8 + (x9 + 0))))))))))≤7) : (x0 + (x1 + (x2 + (x3 + (x4 + (x5 + (x6 + (x7 + (x8 + (x9 + (x10 + (x11 + (x12 + (x13 + (x14 + (x15 + (x16 + (x17 + (x18 + (x19 + 0))))))))))))))))))))≤14 := by
  have joined := Nat.add_le_add k0 (Nat.add_le_add k1 (Nat.add_le_add k2 (Nat.add_le_add k3 (Nat.add_le_add k4 (k5)))))
  have eq : ((x3 + (x6 + (x8 + (x9 + (x12 + (x14 + (x15 + (x17 + (x18 + (x19 + 0))))))))))+((x2 + (x5 + (x7 + (x9 + (x11 + (x13 + (x15 + (x16 + (x18 + (x19 + 0))))))))))+((x1 + (x4 + (x7 + (x8 + (x10 + (x13 + (x14 + (x16 + (x17 + (x19 + 0))))))))))+((x0 + (x4 + (x5 + (x6 + (x10 + (x11 + (x12 + (x16 + (x17 + (x18 + 0))))))))))+((x0 + (x1 + (x2 + (x3 + (x10 + (x11 + (x12 + (x13 + (x14 + (x15 + 0))))))))))+(x0 + (x1 + (x2 + (x3 + (x4 + (x5 + (x6 + (x7 + (x8 + (x9 + 0)))))))))))))))=(x0 + (x1 + (x2 + (x3 + (x4 + (x5 + (x6 + (x7 + (x8 + (x9 + (x10 + (x11 + (x12 + (x13 + (x14 + (x15 + (x16 + (x17 + (x18 + (x19 + 0))))))))))))))))))))+((x0 + (x1 + (x2 + (x3 + (x4 + (x5 + (x6 + (x7 + (x8 + (x9 + (x10 + (x11 + (x12 + (x13 + (x14 + (x15 + (x16 + (x17 + (x18 + (x19 + 0))))))))))))))))))))+(x0 + (x1 + (x2 + (x3 + (x4 + (x5 + (x6 + (x7 + (x8 + (x9 + (x10 + (x11 + (x12 + (x13 + (x14 + (x15 + (x16 + (x17 + (x18 + (x19 + 0))))))))))))))))))))) := by
    simp only [Nat.add_zero] <;> ac_rfl
  rw [eq] at joined
  exact third42 _ joined

theorem fiveBound (p : Nat → Bool)
    (safe : tetraFree five (pickMask p (five.tripleData.map Prod.fst)) = true) :
    pickCount p (five.tripleData.map Prod.fst) ≤ 7 := by
  have bt0 := everyMem safe (show 15 ∈ five.quadMasks from by decide)
  have h0 := fourConstraint p (five.tripleData.map Prod.fst) 1 2 4 8
    (by decide) (by decide) (by decide) (by decide) bt0
  have bt1 := everyMem safe (show 113 ∈ five.quadMasks from by decide)
  have h1 := fourConstraint p (five.tripleData.map Prod.fst) 1 16 32 64
    (by decide) (by decide) (by decide) (by decide) bt1
  have bt2 := everyMem safe (show 402 ∈ five.quadMasks from by decide)
  have h2 := fourConstraint p (five.tripleData.map Prod.fst) 2 16 128 256
    (by decide) (by decide) (by decide) (by decide) bt2
  have bt3 := everyMem safe (show 676 ∈ five.quadMasks from by decide)
  have h3 := fourConstraint p (five.tripleData.map Prod.fst) 4 32 128 512
    (by decide) (by decide) (by decide) (by decide) bt3
  have bt4 := everyMem safe (show 840 ∈ five.quadMasks from by decide)
  have h4 := fourConstraint p (five.tripleData.map Prod.fst) 8 64 256 512
    (by decide) (by decide) (by decide) (by decide) bt4
  exact fiveNumbers (bit (p 1)) (bit (p 2)) (bit (p 4)) (bit (p 8)) (bit (p 16)) (bit (p 32)) (bit (p 64)) (bit (p 128)) (bit (p 256)) (bit (p 512)) h0 h1 h2 h3 h4

theorem sixBound (p : Nat → Bool)
    (safe : tetraFree six (pickMask p (six.tripleData.map Prod.fst)) = true) :
    pickCount p (six.tripleData.map Prod.fst) ≤ 14 := by
  have bt0 := everyMem safe (show 15 ∈ six.quadMasks from by decide)
  have h0 := fourConstraint p (six.tripleData.map Prod.fst) 1 2 4 8
    (by decide) (by decide) (by decide) (by decide) bt0
  have bt1 := everyMem safe (show 113 ∈ six.quadMasks from by decide)
  have h1 := fourConstraint p (six.tripleData.map Prod.fst) 1 16 32 64
    (by decide) (by decide) (by decide) (by decide) bt1
  have bt2 := everyMem safe (show 402 ∈ six.quadMasks from by decide)
  have h2 := fourConstraint p (six.tripleData.map Prod.fst) 2 16 128 256
    (by decide) (by decide) (by decide) (by decide) bt2
  have bt3 := everyMem safe (show 676 ∈ six.quadMasks from by decide)
  have h3 := fourConstraint p (six.tripleData.map Prod.fst) 4 32 128 512
    (by decide) (by decide) (by decide) (by decide) bt3
  have bt4 := everyMem safe (show 840 ∈ six.quadMasks from by decide)
  have h4 := fourConstraint p (six.tripleData.map Prod.fst) 8 64 256 512
    (by decide) (by decide) (by decide) (by decide) bt4
  have bt5 := everyMem safe (show 7169 ∈ six.quadMasks from by decide)
  have h5 := fourConstraint p (six.tripleData.map Prod.fst) 1 1024 2048 4096
    (by decide) (by decide) (by decide) (by decide) bt5
  have bt6 := everyMem safe (show 25602 ∈ six.quadMasks from by decide)
  have h6 := fourConstraint p (six.tripleData.map Prod.fst) 2 1024 8192 16384
    (by decide) (by decide) (by decide) (by decide) bt6
  have bt7 := everyMem safe (show 43012 ∈ six.quadMasks from by decide)
  have h7 := fourConstraint p (six.tripleData.map Prod.fst) 4 2048 8192 32768
    (by decide) (by decide) (by decide) (by decide) bt7
  have bt8 := everyMem safe (show 53256 ∈ six.quadMasks from by decide)
  have h8 := fourConstraint p (six.tripleData.map Prod.fst) 8 4096 16384 32768
    (by decide) (by decide) (by decide) (by decide) bt8
  have bt9 := everyMem safe (show 197648 ∈ six.quadMasks from by decide)
  have h9 := fourConstraint p (six.tripleData.map Prod.fst) 16 1024 65536 131072
    (by decide) (by decide) (by decide) (by decide) bt9
  have bt10 := everyMem safe (show 329760 ∈ six.quadMasks from by decide)
  have h10 := fourConstraint p (six.tripleData.map Prod.fst) 32 2048 65536 262144
    (by decide) (by decide) (by decide) (by decide) bt10
  have bt11 := everyMem safe (show 397376 ∈ six.quadMasks from by decide)
  have h11 := fourConstraint p (six.tripleData.map Prod.fst) 64 4096 131072 262144
    (by decide) (by decide) (by decide) (by decide) bt11
  have bt12 := everyMem safe (show 598144 ∈ six.quadMasks from by decide)
  have h12 := fourConstraint p (six.tripleData.map Prod.fst) 128 8192 65536 524288
    (by decide) (by decide) (by decide) (by decide) bt12
  have bt13 := everyMem safe (show 672000 ∈ six.quadMasks from by decide)
  have h13 := fourConstraint p (six.tripleData.map Prod.fst) 256 16384 131072 524288
    (by decide) (by decide) (by decide) (by decide) bt13
  have bt14 := everyMem safe (show 819712 ∈ six.quadMasks from by decide)
  have h14 := fourConstraint p (six.tripleData.map Prod.fst) 512 32768 262144 524288
    (by decide) (by decide) (by decide) (by decide) bt14
  have five0 := fiveNumbers (bit (p 8)) (bit (p 64)) (bit (p 256)) (bit (p 512)) (bit (p 4096)) (bit (p 16384)) (bit (p 32768)) (bit (p 131072)) (bit (p 262144)) (bit (p 524288)) h4 h8 h11 h13 h14
  have five1 := fiveNumbers (bit (p 4)) (bit (p 32)) (bit (p 128)) (bit (p 512)) (bit (p 2048)) (bit (p 8192)) (bit (p 32768)) (bit (p 65536)) (bit (p 262144)) (bit (p 524288)) h3 h7 h10 h12 h14
  have five2 := fiveNumbers (bit (p 2)) (bit (p 16)) (bit (p 128)) (bit (p 256)) (bit (p 1024)) (bit (p 8192)) (bit (p 16384)) (bit (p 65536)) (bit (p 131072)) (bit (p 524288)) h2 h6 h9 h12 h13
  have five3 := fiveNumbers (bit (p 1)) (bit (p 16)) (bit (p 32)) (bit (p 64)) (bit (p 1024)) (bit (p 2048)) (bit (p 4096)) (bit (p 65536)) (bit (p 131072)) (bit (p 262144)) h1 h5 h9 h10 h11
  have five4 := fiveNumbers (bit (p 1)) (bit (p 2)) (bit (p 4)) (bit (p 8)) (bit (p 1024)) (bit (p 2048)) (bit (p 4096)) (bit (p 8192)) (bit (p 16384)) (bit (p 32768)) h0 h5 h6 h7 h8
  have five5 := fiveNumbers (bit (p 1)) (bit (p 2)) (bit (p 4)) (bit (p 8)) (bit (p 16)) (bit (p 32)) (bit (p 64)) (bit (p 128)) (bit (p 256)) (bit (p 512)) h0 h1 h2 h3 h4
  exact sixNumbers (bit (p 1)) (bit (p 2)) (bit (p 4)) (bit (p 8)) (bit (p 16)) (bit (p 32)) (bit (p 64)) (bit (p 128)) (bit (p 256)) (bit (p 512)) (bit (p 1024)) (bit (p 2048)) (bit (p 4096)) (bit (p 8192)) (bit (p 16384)) (bit (p 32768)) (bit (p 65536)) (bit (p 131072)) (bit (p 262144)) (bit (p 524288)) five0 five1 five2 five3 five4 five5

private theorem boundFiveLink (chosen links : Nat → Bool)
    (safe : tetraFree five (pickMask chosen (five.tripleData.map Prod.fst)) = true)
    (legal : ∀ t ∈ five.tripleData, chosen t.1 = true →
      (t.2 &&& pickMask links (powers 10)) != 0) :
    pickCount chosen (five.tripleData.map Prod.fst)+2*(10-pickCount links (powers 10)) ≤ 21 := by
  have pr := FleetHelpers.MarkedAncestor.allowedProjection chosen
    (fun t => (t.2 &&& pickMask links (powers 10)) != 0) five.tripleData legal
  have k : pickMask chosen (five.tripleData.map Prod.fst) ∈
      fastChoices (hitAtoms five (pickMask links (powers 10)))
      (pickCount chosen (five.tripleData.map Prod.fst)) := by
    rw [pr.1, pr.2]
    exact fastContains _ _
  exact sevenLinkCap (fiveBound chosen safe) (countSelectedLeLength links (powers 10))
    (fastContains links (powers 10)) k safe

theorem capArbitrarySeven (left right ordinary : Nat → Bool)
    (safe : tetraFree five (pickMask ordinary (five.tripleData.map Prod.fst)) = true)
    (ll : ∀ t ∈ five.tripleData, ordinary t.1 = true →
      (t.2 &&& pickMask left (powers 10)) != 0)
    (lr : ∀ t ∈ five.tripleData, ordinary t.1 = true →
      (t.2 &&& pickMask right (powers 10)) != 0) :
    pickCount ordinary (five.tripleData.map Prod.fst) +
      (10-pickCount left (powers 10)) + (10-pickCount right (powers 10)) ≤ 21 := by
  have a := boundFiveLink ordinary left safe ll
  have b := boundFiveLink ordinary right safe lr
  omega

theorem classifyArbitraryEight (left right ordinary : Nat → Bool)
    (high : 34 ≤ pickCount ordinary (six.tripleData.map Prod.fst) +
      (15-pickCount left (powers 15)) + (15-pickCount right (powers 15)))
    (ll : ∀ t ∈ six.tripleData, ordinary t.1 = true →
      (t.2 &&& pickMask left (powers 15)) != 0)
    (lr : ∀ t ∈ six.tripleData, ordinary t.1 = true →
      (t.2 &&& pickMask right (powers 15)) != 0)
    (safe : tetraFree six (pickMask ordinary (six.tripleData.map Prod.fst))=true) :
    ∃ (index : Nat) (rho target : List Nat),
      FleetHelpers.MarkedRelabelling.eightParents[index]? = some target ∧
      FleetHelpers.MarkedRelabelling.matchesFamily 8 (FleetHelpers.MarkedAncestor.assembled
        (pickMask left (powers 15)) (pickMask right (powers 15))
        (pickMask ordinary (six.tripleData.map Prod.fst))) target rho = true :=
  directEightRoot left right ordinary (sixBound ordinary safe) high ll lr safe

#print axioms fiveBound
#print axioms sixBound
#print axioms capArbitrarySeven
#print axioms classifyArbitraryEight
end FleetHelpers.SmallOrdinaryBounds
