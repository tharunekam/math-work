prelude
import Init.Omega

namespace Rule30SharpFlipTransfer

abbrev Orbit := Nat → Int → Bool

def tick (l b r : Bool) := l ^^ (b || r)

def Law (x : Orbit) : Prop :=
  ∀ t z, x (t+1) z=tick (x t (z-1)) (x t z) (x t (z+1))

def bit (b : Bool) : Nat := if b then 1 else 0

def flips (x : Orbit) (a : Nat) (z : Int) : Nat → Nat
  | 0 => 0
  | n+1 => flips x a z n + bit (x (a+n) z ^^ x (a+n+1) z)

private theorem telescope (x : Orbit) (a : Nat) (w z : Int) (factor bound : Nat)
    (pot : Nat → Nat) (bounded : ∀ t, pot t≤bound)
    (step : ∀ t, bit (x t w ^^ x (t+1) w) + pot t ≤
      factor * bit (x t z ^^ x (t+1) z) + pot (t+1)) (n : Nat) :
    flips x a w n ≤ factor * flips x a z n + bound := by
  have total (i : Nat) : flips x a w i + pot a ≤ factor * flips x a z i + pot (a+i) := by
    induction i with
    | zero => simp [flips]
    | succ i ih =>
      have e:=step (a+i)
      simp only [flips,Nat.mul_add,show a+(i+1)=a+i+1 by omega]
      omega
  have h:=total n
  have e:=bounded (a+n)
  omega

/-- Shared binary decision diagram for the finite potential table. -/
def potential3 (b0 b1 b2 b3 b4 : Bool) : Nat :=
  let branch0 : Nat := if b0 then 1 else 0
  let branch1 : Nat := if b0 then 1 else 2
  let branch2 : Nat := if b1 then branch1 else branch0
  let branch3 : Nat := if b0 then 3 else 2
  let branch4 : Nat := if b1 then branch3 else branch1
  let branch5 : Nat := if b2 then branch4 else branch2
  let branch6 : Nat := if b0 then 2 else 3
  let branch7 : Nat := if b0 then 2 else 1
  let branch8 : Nat := if b1 then branch7 else branch6
  let branch9 : Nat := if b0 then 4 else 3
  let branch10 : Nat := if b1 then branch6 else branch9
  let branch11 : Nat := if b2 then branch10 else branch8
  let branch12 : Nat := if b3 then branch11 else branch5
  let branch13 : Nat := if b0 then 3 else 4
  let branch14 : Nat := if b1 then branch3 else branch13
  let branch15 : Nat := if b2 then branch4 else branch14
  let branch16 : Nat := if b3 then branch11 else branch15
  let branch17 : Nat := if b4 then branch16 else branch12
  branch17

set_option maxRecDepth 8192 in
private theorem bounded3 : ∀ b0 b1 b2 b3 b4 : Bool, potential3 b0 b1 b2 b3 b4 ≤ 4 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem local3 : ∀ l b0 b1 b2 b3 b4 r : Bool,
    bit (b0 ^^ (tick l b0 b1)) + potential3 b0 b1 b2 b3 b4 ≤
    3 * bit (b3 ^^ (tick b2 b3 b4)) + potential3 (tick l b0 b1) (tick b0 b1 b2) (tick b1 b2 b3) (tick b2 b3 b4) (tick b3 b4 r) := by decide

private def along3 (x : Orbit) (z : Int) (t : Nat) :=
  potential3 (x t (z-3)) (x t (z-2)) (x t (z-1)) (x t (z)) (x t (z+1))

private theorem step3 (x : Orbit) (law : Law x) (t : Nat) (z : Int) :
    bit (x t (z-3) ^^ x (t+1) (z-3)) + along3 x z t ≤
    3 * bit (x t z ^^ x (t+1) z) + along3 x z (t+1) := by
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
    flips x a (z-3) n ≤ 3 * flips x a z n + 4 :=
  telescope x a (z-3) z 3 4 (along3 x z) (fun _=>bounded3 _ _ _ _ _)
    (fun t=>step3 x law t z) n

/-- Shared binary decision diagram for the finite potential table. -/
def potential6 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Nat :=
  let branch0 : Nat := if b0 then 1 else 0
  let branch1 : Nat := if b0 then 1 else 2
  let branch2 : Nat := if b1 then branch1 else branch0
  let branch3 : Nat := if b0 then 3 else 2
  let branch4 : Nat := if b1 then branch3 else branch1
  let branch5 : Nat := if b2 then branch4 else branch2
  let branch6 : Nat := if b0 then 3 else 4
  let branch7 : Nat := if b1 then branch3 else branch6
  let branch8 : Nat := if b2 then branch3 else branch7
  let branch9 : Nat := if b3 then branch8 else branch5
  let branch10 : Nat := if b0 then 5 else 4
  let branch11 : Nat := if b1 then branch6 else branch10
  let branch12 : Nat := if b2 then branch11 else branch7
  let branch13 : Nat := if b3 then branch12 else branch7
  let branch14 : Nat := if b4 then branch13 else branch9
  let branch15 : Nat := if b1 then branch10 else branch6
  let branch16 : Nat := if b0 then 5 else 6
  let branch17 : Nat := if b1 then branch10 else branch16
  let branch18 : Nat := if b2 then branch17 else branch15
  let branch19 : Nat := if b3 then branch12 else branch18
  let branch20 : Nat := if b2 then branch15 else branch7
  let branch21 : Nat := if b2 then branch7 else branch11
  let branch22 : Nat := if b3 then branch21 else branch20
  let branch23 : Nat := if b4 then branch22 else branch19
  let branch24 : Nat := if b5 then branch23 else branch14
  let branch25 : Nat := if b0 then 4 else 5
  let branch26 : Nat := if b0 then 4 else 3
  let branch27 : Nat := if b1 then branch26 else branch25
  let branch28 : Nat := if b0 then 6 else 5
  let branch29 : Nat := if b1 then branch28 else branch25
  let branch30 : Nat := if b2 then branch29 else branch27
  let branch31 : Nat := if b0 then 6 else 7
  let branch32 : Nat := if b1 then branch31 else branch28
  let branch33 : Nat := if b2 then branch32 else branch29
  let branch34 : Nat := if b3 then branch33 else branch30
  let branch35 : Nat := if b0 then 2 else 3
  let branch36 : Nat := if b1 then branch26 else branch35
  let branch37 : Nat := if b2 then branch36 else branch27
  let branch38 : Nat := if b1 then branch25 else branch28
  let branch39 : Nat := if b2 then branch27 else branch38
  let branch40 : Nat := if b3 then branch39 else branch37
  let branch41 : Nat := if b4 then branch40 else branch34
  let branch42 : Nat := if b1 then branch28 else branch31
  let branch43 : Nat := if b2 then branch29 else branch42
  let branch44 : Nat := if b3 then branch43 else branch39
  let branch45 : Nat := if b0 then 8 else 7
  let branch46 : Nat := if b1 then branch45 else branch31
  let branch47 : Nat := if b2 then branch42 else branch46
  let branch48 : Nat := if b2 then branch38 else branch42
  let branch49 : Nat := if b3 then branch48 else branch47
  let branch50 : Nat := if b4 then branch49 else branch44
  let branch51 : Nat := if b5 then branch50 else branch41
  let branch52 : Nat := if b6 then branch51 else branch24
  let branch53 : Nat := if b0 then 7 else 8
  let branch54 : Nat := if b0 then 7 else 6
  let branch55 : Nat := if b1 then branch54 else branch53
  let branch56 : Nat := if b1 then branch54 else branch16
  let branch57 : Nat := if b2 then branch56 else branch55
  let branch58 : Nat := if b1 then branch16 else branch54
  let branch59 : Nat := if b2 then branch58 else branch17
  let branch60 : Nat := if b3 then branch59 else branch57
  let branch61 : Nat := if b2 then branch56 else branch17
  let branch62 : Nat := if b1 then branch16 else branch10
  let branch63 : Nat := if b2 then branch10 else branch62
  let branch64 : Nat := if b3 then branch63 else branch61
  let branch65 : Nat := if b4 then branch64 else branch60
  let branch66 : Nat := if b2 then branch17 else branch11
  let branch67 : Nat := if b3 then branch61 else branch66
  let branch68 : Nat := if b4 then branch67 else branch19
  let branch69 : Nat := if b5 then branch68 else branch65
  let branch70 : Nat := if b6 then branch51 else branch69
  let branch71 : Nat := if b7 then branch70 else branch52
  branch71

set_option maxRecDepth 8192 in
private theorem bounded6 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool, potential6 b0 b1 b2 b3 b4 b5 b6 b7 ≤ 8 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem local6 : ∀ l b0 b1 b2 b3 b4 b5 b6 b7 r : Bool,
    bit (b0 ^^ (tick l b0 b1)) + potential6 b0 b1 b2 b3 b4 b5 b6 b7 ≤
    5 * bit (b6 ^^ (tick b5 b6 b7)) + potential6 (tick l b0 b1) (tick b0 b1 b2) (tick b1 b2 b3) (tick b2 b3 b4) (tick b3 b4 b5) (tick b4 b5 b6) (tick b5 b6 b7) (tick b6 b7 r) := by decide

private def along6 (x : Orbit) (z : Int) (t : Nat) :=
  potential6 (x t (z-6)) (x t (z-5)) (x t (z-4)) (x t (z-3)) (x t (z-2)) (x t (z-1)) (x t (z)) (x t (z+1))

private theorem step6 (x : Orbit) (law : Law x) (t : Nat) (z : Int) :
    bit (x t (z-6) ^^ x (t+1) (z-6)) + along6 x z t ≤
    5 * bit (x t z ^^ x (t+1) z) + along6 x z (t+1) := by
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
    flips x a (z-6) n ≤ 5 * flips x a z n + 8 :=
  telescope x a (z-6) z 5 8 (along6 x z) (fun _=>bounded6 _ _ _ _ _ _ _ _)
    (fun t=>step6 x law t z) n

end Rule30SharpFlipTransfer
#print axioms Rule30SharpFlipTransfer.west3
#print axioms Rule30SharpFlipTransfer.west6
