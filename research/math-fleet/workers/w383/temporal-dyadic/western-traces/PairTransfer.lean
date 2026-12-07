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
    simp only [flips,pairs,Nat.mul_add]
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
      simp only [pairs,Nat.mul_add]
      omega
  have h:=total n
  have e:=bounded (a+n)
  omega

private def table3 : Array Nat := #[
  0, 0, 1, 0, 1, 0, 1, 1, 3, 2, 2, 2, 3, 3, 3, 2,
  2, 1, 1, 1, 1, 0, 1, 1, 3, 2, 2, 2, 3, 3, 3, 2]

/-- Index bits run from the westernmost cell to the easternmost cell. -/
def potential3 (b0 b1 b2 b3 b4 : Bool) : Nat :=
  table3[bit b0 + 2*bit b1 + 4*bit b2 + 8*bit b3 + 16*bit b4]!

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
    pairs x a (z-3) n ≤ 3 * pairs x a z n + 3 := by
  apply telescope x a (z-3) z 3 3 (along3 x z) (fun _=>bounded3 _ _ _ _ _)
    (n:=n)
  intro t
  simpa only [show z-3-1=z-4 by omega] using step3 x law t z

private def table6 : Array Nat := #[
  0, 0, 1, 0, 1, 0, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1,
  2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 2, 2, 1,
  2, 1, 2, 2, 3, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 1,
  2, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 1, 2, 1, 1, 1,
  5, 4, 4, 4, 5, 4, 5, 5, 5, 4, 5, 5, 5, 5, 6, 5,
  5, 4, 4, 4, 4, 3, 4, 4, 5, 5, 5, 4, 5, 4, 4, 4,
  5, 5, 5, 4, 5, 4, 4, 4, 6, 5, 5, 5, 5, 4, 5, 5,
  6, 5, 6, 6, 6, 5, 5, 5, 6, 5, 5, 5, 5, 5, 5, 4,
  4, 3, 3, 3, 3, 2, 3, 3, 3, 2, 2, 2, 3, 3, 3, 2,
  3, 2, 2, 2, 3, 2, 3, 3, 2, 2, 3, 2, 2, 2, 2, 2,
  2, 1, 2, 2, 3, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 1,
  2, 2, 2, 1, 3, 2, 2, 2, 3, 2, 2, 2, 3, 2, 3, 3,
  5, 4, 4, 4, 5, 4, 5, 5, 5, 4, 5, 5, 5, 5, 6, 5,
  5, 4, 4, 4, 4, 3, 4, 4, 5, 5, 5, 4, 5, 4, 4, 4,
  5, 5, 5, 4, 5, 4, 4, 4, 6, 5, 5, 5, 5, 4, 5, 5,
  6, 5, 6, 6, 6, 5, 5, 5, 6, 5, 5, 5, 5, 5, 5, 4]

/-- Index bits run from the westernmost cell to the easternmost cell. -/
def potential6 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Nat :=
  table6[bit b0 + 2*bit b1 + 4*bit b2 + 8*bit b3 + 16*bit b4 + 32*bit b5 + 64*bit b6 + 128*bit b7]!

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
    pairs x a (z-6) n ≤ 5 * pairs x a z n + 6 := by
  apply telescope x a (z-6) z 5 6 (along6 x z) (fun _=>bounded6 _ _ _ _ _ _ _ _)
    (n:=n)
  intro t
  simpa only [show z-6-1=z-7 by omega] using step6 x law t z

end Rule30PairTransfer
#print axioms Rule30PairTransfer.west3
#print axioms Rule30PairTransfer.west6

#print axioms Rule30PairTransfer.exact_flip_count
