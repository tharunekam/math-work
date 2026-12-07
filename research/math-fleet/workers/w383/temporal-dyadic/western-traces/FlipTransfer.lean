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
      simp only [flips,Nat.mul_add]
      omega
  have h:=total n
  have e:=bounded (a+n)
  omega

private def table3 : Array Nat := #[
  0, 1, 2, 1, 2, 1, 2, 3, 3, 2, 1, 2, 3, 4, 3, 2,
  4, 3, 2, 3, 2, 1, 2, 3, 3, 2, 1, 2, 3, 4, 3, 2]

/-- Index bits run from the westernmost cell to the easternmost cell. -/
def potential3 (b0 b1 b2 b3 b4 : Bool) : Nat :=
  table3[bit b0 + 2*bit b1 + 4*bit b2 + 8*bit b3 + 16*bit b4]!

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
  unfold along3
  simp only [law,show (z-3)-1=z-4 by omega,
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

private def table6 : Array Nat := #[
  0, 1, 2, 1, 2, 1, 2, 3, 4, 3, 2, 3, 2, 3, 2, 3,
  4, 3, 2, 3, 4, 3, 2, 3, 4, 3, 2, 3, 4, 5, 4, 3,
  4, 3, 4, 5, 6, 5, 4, 5, 4, 3, 2, 3, 4, 5, 4, 3,
  4, 3, 2, 3, 4, 3, 4, 5, 4, 5, 4, 3, 4, 3, 2, 3,
  5, 4, 3, 4, 5, 4, 5, 6, 5, 4, 5, 6, 5, 6, 7, 6,
  5, 4, 3, 4, 3, 2, 3, 4, 5, 6, 5, 4, 5, 4, 3, 4,
  5, 6, 5, 4, 5, 4, 3, 4, 7, 6, 5, 6, 5, 4, 5, 6,
  7, 6, 7, 8, 7, 6, 5, 6, 7, 6, 5, 6, 5, 6, 5, 4,
  8, 7, 6, 7, 6, 5, 6, 7, 6, 5, 4, 5, 6, 7, 6, 5,
  6, 5, 4, 5, 6, 5, 6, 7, 4, 5, 6, 5, 4, 5, 4, 5,
  4, 3, 4, 5, 6, 5, 4, 5, 4, 3, 2, 3, 4, 5, 4, 3,
  4, 5, 4, 3, 6, 5, 4, 5, 6, 5, 4, 5, 6, 5, 6, 7,
  5, 4, 3, 4, 5, 4, 5, 6, 5, 4, 5, 6, 5, 6, 7, 6,
  5, 4, 3, 4, 3, 2, 3, 4, 5, 6, 5, 4, 5, 4, 3, 4,
  5, 6, 5, 4, 5, 4, 3, 4, 7, 6, 5, 6, 5, 4, 5, 6,
  7, 6, 7, 8, 7, 6, 5, 6, 7, 6, 5, 6, 5, 6, 5, 4]

/-- Index bits run from the westernmost cell to the easternmost cell. -/
def potential6 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Nat :=
  table6[bit b0 + 2*bit b1 + 4*bit b2 + 8*bit b3 + 16*bit b4 + 32*bit b5 + 64*bit b6 + 128*bit b7]!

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
  unfold along6
  simp only [law,show (z-6)-1=z-7 by omega,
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
