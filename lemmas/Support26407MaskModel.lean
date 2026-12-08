prelude
import Support26407DirectX

/-! Direct tests on the published 26407 ordinary-prime support masks.
Bit zero is the first named prime in the list for the relevant arm. -/
namespace Support26407DirectMasks
open Repeated41TailEulerOvershoot

inductive Arm where | x | y deriving DecidableEq, Repr
inductive Reason where | supplier | euler | remaining deriving DecidableEq, Repr

def names : Arm → List Nat
  | .x => [671743,1048447,1048573,2096893,4194271]
  | .y => [10747903,13520383,13676287,13770751,16777183,33554167]

def anchors (a : Arm) : List Nat :=
  fixed ++ (match a with
    | .x => [26407,131071,166783,524287]
    | .y => [26407,131071,262111,524287,524221,671743,4194271])

def choose (m : Nat) : List Nat → List Nat
  | [] => []
  | p :: ps => if m % 2 = 1 then p :: choose (m / 2) ps else choose (m / 2) ps

def selected (a : Arm) (m : Nat) := choose m (names a)

def classify (a : Arm) (m : Nat) : Reason :=
  let S := selected a m
  let K := anchors a ++ S
  if 2096893 ∈ S ∧ 1048447 ∈ names a ∧ 1048447 ∉ S then .supplier
  else if K.Nodup ∧ 2*K.prod < numerator K then .euler else .remaining

/-- Any mask recording the membership of the named primes in an actual
balanced support passes both tests. Numeric certificates are internal to
the classifier. The supplier premise is the ordinary-prime successor law. -/
theorem support_passes (a : Arm) (m : Nat) {u v : Nat} (hu : 0<u) (hv : 0<v)
    (V : List Nat) (pos : ∀q∈V, 0<q) (base : anchors a ⊆ V)
    (present : selected a m ⊆ V) (complete : ∀q∈names a, q∈V → q∈selected a m)
    (child : ∀p∈V, ∀q, Repeated41TailRows.PrimeDivisors q → q≠2 → q≠41 → q∣p+1 → q∈V)
    (balance : (u+1)*(v+1)*numerator V = 2*u*v*V.prod) : classify a m = .remaining := by
  have closed : ¬(2096893∈selected a m ∧ 1048447∈names a ∧ 1048447∉selected a m) := by
    rintro ⟨donor,known,absent⟩
    have forced := Support26407DirectX.successor_2096893 child (present donor)
    exact absent (complete _ known forced)
  have bound : ¬((anchors a ++ selected a m).Nodup ∧
      2*(anchors a ++ selected a m).prod < numerator (anchors a ++ selected a m)) := by
    rintro ⟨nd,over⟩
    apply excess hu hv V (anchors a ++ selected a m) pos nd _ over balance
    intro q hq
    exact (List.mem_append.mp hq).elim (fun h => base h) (fun h => present h)
  simp only [classify,if_neg closed,if_neg bound]

def rows (a : Arm) (why : Reason) : List Nat :=
  (List.range (2^(names a).length)).filter (fun m => decide (classify a m = why))

#print axioms support_passes
end Support26407DirectMasks
