prelude
import Init.Data.Nat.Bitwise.Lemmas
import Init.Data.List.Lemmas
import Init.Omega

namespace Green14Parallel

def readLane (word w l q : Nat) : Bool := word.testBit (q*w+l)

theorem readRight (word w l q k : Nat) :
    readLane (word >>> (k*w)) w l q = readLane word w l (q+k) := by
  simp only [readLane,Nat.testBit_shiftRight,Nat.add_mul]
  rw [show k*w+(q*w+l)=q*w+k*w+l by omega]

theorem readLeft (word w l q k : Nat) (lane : l<w) :
    readLane (word <<< (k*w)) w l q =
      (if q<k then false else readLane word w l (q-k)) := by
  simp only [readLane,Nat.testBit_shiftLeft]
  by_cases before : q<k
  · have h : q*w+l < k*w := by
      calc
        q*w+l < q*w+w := by omega
        _ = (q+1)*w := by simp [Nat.add_mul]
        _ ≤ k*w := Nat.mul_le_mul_right w (by omega)
    simp [before,Nat.not_le.mpr h]
  · have le : k≤q := by omega
    have a : k*w≤q*w := Nat.mul_le_mul_right w le
    have b : k*w≤q*w+l := by omega
    rw [if_neg before,decide_eq_true b,Bool.true_and]
    congr 1
    rw [Nat.sub_mul]
    omega

structure Plane where
  distance : Nat
  yes : Nat
  no : Nat

def Plane.Routes (p : Plane) (w l rows : Nat) (choice : Bool) : Prop :=
  ∀ q, readLane p.yes w l q = (decide (q<rows) && choice) ∧
       readLane p.no w l q = (decide (q<rows) && !choice)

def rightStep (word w : Nat) (p : Plane) : Nat :=
  (word &&& p.no) ||| ((word >>> (p.distance*w)) &&& p.yes)

def leftStep (word w : Nat) (p : Plane) : Nat :=
  (word &&& p.no) ||| ((word <<< (p.distance*w)) &&& p.yes)

def rightScalar (x : Nat → Bool) (k rows : Nat) (choice : Bool) (q : Nat) : Bool :=
  decide (q<rows) && if choice then x (q+k) else x q

def leftScalar (x : Nat → Bool) (k rows : Nat) (choice : Bool) (q : Nat) : Bool :=
  decide (q<rows) && if choice then (if q<k then false else x (q-k)) else x q

theorem rightStep_ok (word w l rows : Nat) (p : Plane) (selected : Bool)
    (route : p.Routes w l rows selected) (q : Nat) :
    readLane (rightStep word w p) w l q =
    rightScalar (readLane word w l) p.distance rows selected q := by
  have h : readLane (rightStep word w p) w l q =
      (readLane word w l q && readLane p.no w l q ||
       readLane (word >>> (p.distance*w)) w l q && readLane p.yes w l q) := by
    simp only [readLane,rightStep,Nat.testBit_or,Nat.testBit_and]
  rw [h,(route q).1,(route q).2,readRight]
  cases selected <;> by_cases z : q<rows <;> simp [rightScalar,z]

theorem leftStep_ok (word w l rows : Nat) (p : Plane) (selected : Bool)
    (lane : l<w) (route : p.Routes w l rows selected) (q : Nat) :
    readLane (leftStep word w p) w l q =
    leftScalar (readLane word w l) p.distance rows selected q := by
  have h : readLane (leftStep word w p) w l q =
      (readLane word w l q && readLane p.no w l q ||
       readLane (word <<< (p.distance*w)) w l q && readLane p.yes w l q) := by
    simp only [readLane,leftStep,Nat.testBit_or,Nat.testBit_and]
  rw [h,(route q).1,(route q).2,readLeft _ _ _ _ _ lane]
  cases selected <;> by_cases z : q<rows <;> simp [leftScalar,z]

def barrel (op : Nat → Nat → Plane → Nat) (w : Nat) : List Plane → Nat → Nat
  | [], word => word
  | p::ps, word => barrel op w ps (op word w p)

def scalar (op : (Nat → Bool) → Nat → Nat → Bool → Nat → Bool) (rows : Nat)
    (flag : Plane → Bool) : List Plane → (Nat → Bool) → Nat → Bool
  | [], x => x
  | p::ps,x => scalar op rows flag ps (op x p.distance rows (flag p))

theorem barrel_ok (w l rows : Nat) (op : Nat → Nat → Plane → Nat)
    (spec : (Nat → Bool) → Nat → Nat → Bool → Nat → Bool) (flag : Plane → Bool)
    (planes : List Plane)
    (valid : ∀ p ∈ planes, ∀ word q, readLane (op word w p) w l q =
      spec (readLane word w l) p.distance rows (flag p) q)
    (word q : Nat) : readLane (barrel op w planes word) w l q =
                    scalar spec rows flag planes (readLane word w l) q := by
  induction planes generalizing word with
  | nil => rfl
  | cons p ps ih =>
    rw [barrel,scalar,ih (fun z hz => valid z (List.mem_cons_of_mem _ hz))]
    rw [show readLane (op word w p) w l =
           spec (readLane word w l) p.distance rows (flag p)
        from funext (valid p (by simp) word)]

#print axioms readLeft
#print axioms rightStep_ok
#print axioms leftStep_ok
#print axioms barrel_ok
end Green14Parallel
