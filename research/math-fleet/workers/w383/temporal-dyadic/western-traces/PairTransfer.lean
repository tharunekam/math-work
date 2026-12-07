prelude
import FlipTransfer

namespace Rule30PairTransfer
open Rule30SharpFlipTransfer (Orbit Law tick bit flips)

/-- Count the spatial occurrences of 11 with right endpoint z. -/
def pairs (x : Orbit) (a : Nat) (z : Int) : Nat → Nat
  | 0 => 0
  | n+1 => pairs x a z n + bit (x (a+n) (z-1) && x (a+n) z)

private theorem fall : ∀ l b r : Bool,
    bit (b ^^ tick l b r) + bit b = 2 * bit (l && b) + bit (tick l b r) := by decide

/-- A black center falls exactly when its western neighbor is black. -/
theorem exact_flip_count (x : Orbit) (law : Law x) (a n : Nat) (z : Int) :
    flips x a z n + bit (x a z) = 2 * pairs x a z n + bit (x (a+n) z) := by
  induction n with
  | zero => simp [flips,pairs]
  | succ n ih =>
    have h:=fall (x (a+n) (z-1)) (x (a+n) z) (x (a+n) (z+1))
    rw [←law] at h
    simp only [flips,pairs,Nat.mul_add,show a+(n+1)=a+n+1 by omega]
    omega

private theorem telescope (x : Orbit) (a : Nat) (w z : Int) (factor bound : Nat)
    (pot : Nat → Nat) (bounded : ∀ t, pot t≤bound)
    (step : ∀ t, bit (x t (w-1) && x t w) + pot t ≤
      factor * bit (x t (z-1) && x t z) + pot (t+1)) (n : Nat) :
    pairs x a w n ≤ factor * pairs x a z n + bound := by
  have total (i : Nat) : pairs x a w i + pot a ≤ factor * pairs x a z i + pot (a+i) := by
    induction i with
    | zero => simp [pairs]
    | succ i ih =>
      have e:=step (a+i)
      simp only [pairs,Nat.mul_add,show a+(i+1)=a+i+1 by omega]
      omega
  have h:=total n
  have e:=bounded (a+n)
  omega

/-- Shared binary decision diagram for the adjacent-pair potential. -/
def potential3 (b0 b1 b2 b3 b4 : Bool) : Nat :=
  let branch0 : Nat := if b0 then 0 else 1
  let branch1 : Nat := if b1 then branch0 else 0
  let branch2 : Nat := if b1 then 1 else branch0
  let branch3 : Nat := if b2 then branch2 else branch1
  let branch4 : Nat := if b0 then 2 else 3
  let branch5 : Nat := if b1 then 2 else branch4
  let branch6 : Nat := if b1 then branch4 else 3
  let branch7 : Nat := if b2 then branch6 else branch5
  let branch8 : Nat := if b3 then branch7 else branch3
  let branch9 : Nat := if b0 then 1 else 2
  let branch10 : Nat := if b1 then 1 else branch9
  let branch11 : Nat := if b2 then branch2 else branch10
  let branch12 : Nat := if b3 then branch7 else branch11
  let branch13 : Nat := if b4 then branch12 else branch8
  branch13

set_option maxRecDepth 8192 in
private theorem bounded3 : ∀ b0 b1 b2 b3 b4 : Bool, potential3 b0 b1 b2 b3 b4 ≤ 3 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem local3 : ∀ l b0 b1 b2 b3 b4 r : Bool,
    bit (l && b0) + potential3 b0 b1 b2 b3 b4 ≤
    3 * bit (b2 && b3) + potential3 (tick l b0 b1) (tick b0 b1 b2) (tick b1 b2 b3) (tick b2 b3 b4) (tick b3 b4 r) := by decide

private def along3 (x : Orbit) (z : Int) (t : Nat) :=
  potential3 (x t (z-3)) (x t (z-2)) (x t (z-1)) (x t (z)) (x t (z+1))

private theorem step3 (x : Orbit) (law : Law x) (t : Nat) (z : Int) :
    bit (x t (z-4) && x t (z-3)) + along3 x z t ≤
    3 * bit (x t (z-1) && x t z) + along3 x z (t+1) := by
  have forward (s : Nat) (i : Int) : x (s+1) i=tick (x s (i-1)) (x s i) (x s (i+1)) := law s i
  unfold along3
  simp only [forward,show (z-3)-1=z-4 by omega,
    show (z-3)+1=z-2 by omega,
    show (z-2)-1=z-3 by omega,
    show (z-2)+1=z-1 by omega,
    show (z-1)-1=z-2 by omega,
    show (z-1)+1=z by omega,
    show (z+1)-1=z by omega,
    show (z+1)+1=z+2 by omega]
  exact local3 _ _ _ _ _ _ _

/-- Every true Rule 30 orbit obeys this estimate over every finite interval. -/
theorem west3 (x : Orbit) (law : Law x) (a n : Nat) (z : Int) :
    pairs x a (z-3) n ≤ 3 * pairs x a z n + 3 := by
  apply telescope x a (z-3) z 3 3 (along3 x z) (fun _=>bounded3 _ _ _ _ _)
    (n:=n)
  intro t
  simpa only [show z-3-1=z-4 by omega] using step3 x law t z

/-- Shared binary decision diagram for the adjacent-pair potential. -/
def potential6 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Nat :=
  let branch0 : Nat := if b0 then 0 else 1
  let branch1 : Nat := if b1 then branch0 else 0
  let branch2 : Nat := if b1 then 1 else branch0
  let branch3 : Nat := if b2 then branch2 else branch1
  let branch4 : Nat := if b0 then 1 else 2
  let branch5 : Nat := if b1 then 1 else branch4
  let branch6 : Nat := if b2 then 1 else branch5
  let branch7 : Nat := if b3 then branch6 else branch3
  let branch8 : Nat := if b1 then branch4 else 2
  let branch9 : Nat := if b2 then branch8 else branch5
  let branch10 : Nat := if b3 then branch9 else branch5
  let branch11 : Nat := if b4 then branch10 else branch7
  let branch12 : Nat := if b1 then 2 else branch4
  let branch13 : Nat := if b0 then 2 else 3
  let branch14 : Nat := if b1 then 2 else branch13
  let branch15 : Nat := if b2 then branch14 else branch12
  let branch16 : Nat := if b3 then branch9 else branch15
  let branch17 : Nat := if b2 then branch12 else branch5
  let branch18 : Nat := if b2 then branch5 else branch8
  let branch19 : Nat := if b3 then branch18 else branch17
  let branch20 : Nat := if b4 then branch19 else branch16
  let branch21 : Nat := if b5 then branch20 else branch11
  let branch22 : Nat := if b0 then 4 else 5
  let branch23 : Nat := if b1 then 4 else branch22
  let branch24 : Nat := if b1 then 5 else branch22
  let branch25 : Nat := if b2 then branch24 else branch23
  let branch26 : Nat := if b0 then 5 else 6
  let branch27 : Nat := if b1 then branch26 else 5
  let branch28 : Nat := if b2 then branch27 else branch24
  let branch29 : Nat := if b3 then branch28 else branch25
  let branch30 : Nat := if b0 then 3 else 4
  let branch31 : Nat := if b1 then 4 else branch30
  let branch32 : Nat := if b2 then branch31 else branch23
  let branch33 : Nat := if b1 then branch22 else 5
  let branch34 : Nat := if b2 then branch23 else branch33
  let branch35 : Nat := if b3 then branch34 else branch32
  let branch36 : Nat := if b4 then branch35 else branch29
  let branch37 : Nat := if b1 then 5 else branch26
  let branch38 : Nat := if b2 then branch24 else branch37
  let branch39 : Nat := if b3 then branch38 else branch34
  let branch40 : Nat := if b1 then 6 else branch26
  let branch41 : Nat := if b2 then branch37 else branch40
  let branch42 : Nat := if b2 then branch33 else branch37
  let branch43 : Nat := if b3 then branch42 else branch41
  let branch44 : Nat := if b4 then branch43 else branch39
  let branch45 : Nat := if b5 then branch44 else branch36
  let branch46 : Nat := if b6 then branch45 else branch21
  let branch47 : Nat := if b1 then 3 else branch30
  let branch48 : Nat := if b1 then 3 else branch13
  let branch49 : Nat := if b2 then branch48 else branch47
  let branch50 : Nat := if b1 then branch13 else 3
  let branch51 : Nat := if b2 then branch50 else branch14
  let branch52 : Nat := if b3 then branch51 else branch49
  let branch53 : Nat := if b2 then branch48 else branch14
  let branch54 : Nat := if b1 then branch13 else 2
  let branch55 : Nat := if b2 then 2 else branch54
  let branch56 : Nat := if b3 then branch55 else branch53
  let branch57 : Nat := if b4 then branch56 else branch52
  let branch58 : Nat := if b2 then branch14 else branch8
  let branch59 : Nat := if b3 then branch53 else branch58
  let branch60 : Nat := if b4 then branch59 else branch16
  let branch61 : Nat := if b5 then branch60 else branch57
  let branch62 : Nat := if b6 then branch45 else branch61
  let branch63 : Nat := if b7 then branch62 else branch46
  branch63

set_option maxRecDepth 8192 in
private theorem bounded6 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool, potential6 b0 b1 b2 b3 b4 b5 b6 b7 ≤ 6 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem local6 : ∀ l b0 b1 b2 b3 b4 b5 b6 b7 r : Bool,
    bit (l && b0) + potential6 b0 b1 b2 b3 b4 b5 b6 b7 ≤
    5 * bit (b5 && b6) + potential6 (tick l b0 b1) (tick b0 b1 b2) (tick b1 b2 b3) (tick b2 b3 b4) (tick b3 b4 b5) (tick b4 b5 b6) (tick b5 b6 b7) (tick b6 b7 r) := by decide

private def along6 (x : Orbit) (z : Int) (t : Nat) :=
  potential6 (x t (z-6)) (x t (z-5)) (x t (z-4)) (x t (z-3)) (x t (z-2)) (x t (z-1)) (x t (z)) (x t (z+1))

private theorem step6 (x : Orbit) (law : Law x) (t : Nat) (z : Int) :
    bit (x t (z-7) && x t (z-6)) + along6 x z t ≤
    5 * bit (x t (z-1) && x t z) + along6 x z (t+1) := by
  have forward (s : Nat) (i : Int) : x (s+1) i=tick (x s (i-1)) (x s i) (x s (i+1)) := law s i
  unfold along6
  simp only [forward,show (z-6)-1=z-7 by omega,
    show (z-6)+1=z-5 by omega,
    show (z-5)-1=z-6 by omega,
    show (z-5)+1=z-4 by omega,
    show (z-4)-1=z-5 by omega,
    show (z-4)+1=z-3 by omega,
    show (z-3)-1=z-4 by omega,
    show (z-3)+1=z-2 by omega,
    show (z-2)-1=z-3 by omega,
    show (z-2)+1=z-1 by omega,
    show (z-1)-1=z-2 by omega,
    show (z-1)+1=z by omega,
    show (z+1)-1=z by omega,
    show (z+1)+1=z+2 by omega]
  exact local6 _ _ _ _ _ _ _ _ _ _

/-- Every true Rule 30 orbit obeys this estimate over every finite interval. -/
theorem west6 (x : Orbit) (law : Law x) (a n : Nat) (z : Int) :
    pairs x a (z-6) n ≤ 5 * pairs x a z n + 6 := by
  apply telescope x a (z-6) z 5 6 (along6 x z) (fun _=>bounded6 _ _ _ _ _ _ _ _)
    (n:=n)
  intro t
  simpa only [show z-6-1=z-7 by omega] using step6 x law t z

end Rule30PairTransfer
#print axioms Rule30PairTransfer.west3
#print axioms Rule30PairTransfer.west6

#print axioms Rule30PairTransfer.exact_flip_count
