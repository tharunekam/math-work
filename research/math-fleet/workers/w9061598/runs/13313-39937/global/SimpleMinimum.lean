prelude
import Init.Omega
import Init.Data.Nat.Lemmas
import Init.Data.List.Basic

/-! Uniform arithmetic estimates for the first unlisted simple prime. -/
namespace E1052SimpleMinimum

/-- Clearing the denominators in the finite geometric sum with ratio a/b. -/
def geometricNumerator (a b : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => b * geometricNumerator a b n + a^(n+1)

theorem geometric_identity {a b : Nat} (hab : a ≤ b) (n : Nat) :
    (b-a)*geometricNumerator a b n + a^(n+1) = b^(n+1) := by
  induction n with
  | zero => simpa [geometricNumerator] using Nat.sub_add_cancel hab
  | succ n ih =>
    have split : b-a+a = b := Nat.sub_add_cancel hab
    calc (b-a)*geometricNumerator a b (n+1) + a^(n+1+1) =
        b*((b-a)*geometricNumerator a b n) + ((b-a)+a)*a^(n+1) := by
          simp only [geometricNumerator,Nat.mul_add,Nat.add_mul,Nat.pow_succ,
            Nat.mul_assoc,Nat.mul_comm,Nat.add_assoc]
       _ = b*((b-a)*geometricNumerator a b n + a^(n+1)) := by rw [split,Nat.mul_add]
       _ = b^(n+1+1) := by rw [ih, Nat.pow_succ b (n+1), Nat.mul_comm]

def denominator : List Nat → Nat
  | [] => 1
  | q::qs => q * denominator qs

def successorProduct : List Nat → Nat
  | [] => 1
  | q::qs => (q+1)*successorProduct qs

def omissionMass : List Nat → Nat
  | [] => 0
  | q::qs => successorProduct qs + (q+1)*omissionMass qs

/-- Clearing denominators in 1−∏ q/(q+1) ≤ ∑ 1/(q+1). -/
theorem reciprocal_union (qs : List Nat) :
    successorProduct qs ≤ denominator qs + omissionMass qs := by
  induction qs with
  | nil => decide
  | cons q qs ih =>
    have h := Nat.mul_le_mul_left q ih
    change (q+1)*successorProduct qs ≤ q*denominator qs +
      (successorProduct qs+(q+1)*omissionMass qs)
    rw [Nat.mul_add] at h
    simp only [Nat.add_mul,Nat.one_mul]
    omega

theorem successor_scale {l q : Nat} (hq : l ≤ q) : l*(q+1) ≤ (l+1)*q := by
  rw [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
  omega

#print axioms geometric_identity
#print axioms reciprocal_union

def L : Nat := 125000
def repeatedFloor : Nat := 5815
def rootN (k l : Nat) := (9+4*(k+1))*repeatedFloor*(repeatedFloor-k) + 3*(l+1)*k^2
def rootD (k l : Nat) := 3*l*repeatedFloor*(repeatedFloor-k)

theorem exact_lower :
    1000000*4194304*(2^48+1)*(5815^2+1)^16 <
      (1000000-449)*4196191*2^48*(5815^2)^16 := by decide +kernel

theorem exact_upper :
    1000000*(rootN 16 L)*(2*L-1) < 426*(rootD 16 L)*(L-1) := by decide +kernel

/-- The injection into the unlisted simple divisors leaves more than half the harmonic mass at roots. -/
theorem edge_bound {p q l weightP weightQ : Nat} (hl : 0 < l) (hp : l ≤ p)
    (hq : 2*p ≤ q+1) (weights : p*weightP = q*weightQ) :
    (2*l-1)*weightQ ≤ l*weightP := by
  have e := Nat.mul_le_mul_left l hq
  rw [Nat.mul_add,Nat.mul_one] at e
  have eq : (2*l-1)*p+p = l*(2*p) := by
    have a : 2*l-1+1 = 2*l := by omega
    calc (2*l-1)*p+p = ((2*l-1)+1)*p := by rw [Nat.add_mul,Nat.one_mul]
         _ = l*(2*p) := by rw [a]; simp only [Nat.mul_left_comm,Nat.mul_comm]
  have hcore : (2*l-1)*p ≤ l*q := by omega
  have scaled := Nat.mul_le_mul_right weightQ hcore
  have left : ((2*l-1)*p)*weightQ = p*((2*l-1)*weightQ) := by simp only [Nat.mul_left_comm,Nat.mul_comm]
  have right : (l*q)*weightQ = p*(l*weightP) := by
    calc (l*q)*weightQ = l*(q*weightQ) := Nat.mul_assoc _ _ _
         _ = l*(p*weightP) := by rw [weights]
         _ = p*(l*weightP) := by simp only [Nat.mul_left_comm]
  rw [left,right] at scaled
  exact Nat.le_of_mul_le_mul_left scaled (by omega)

def sum : List Nat → Nat
  | [] => 0
  | n::xs => n+sum xs

def drops : Nat → List Nat → Prop
  | _, [] => True
  | x, y::ys => 4*y ≤ x ∧ drops y ys

/-- A dyadic class restricted to one parity has adjacent reciprocal weights in ratio at most 1/4. -/
theorem geometric_four (start : Nat) (xs : List Nat)
    (h : drops start xs) :
    3*sum (start::xs) ≤ 4*start := by
  induction xs generalizing start with
  | nil => simp [sum]; omega
  | cons next xs ih =>
    obtain ⟨step,rest⟩ := h
    have htail := ih next rest
    change 3*(start+sum (next::xs)) ≤ 4*start
    omega

/-- Recorder interface for scaled harmonic weights sharing the same positive unit. -/
theorem impossible_partition (units attached roots : Nat)
    (edges : (2*L-1)*attached ≤ L*(attached+roots))
    (rootBound : rootD 16 L*roots ≤ rootN 16 L*units)
    (abundance : 449*units < 1000000*(attached+roots)) : False := by
  simp only [rootD,rootN,L,repeatedFloor,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceAdd] at edges rootBound
  omega

def firstLimit : Nat → Nat
  | 4 => 43200
  | 5 => 49200
  | 6 => 55200
  | 7 => 61300
  | 8 => 67400
  | 9 => 73600
  | 10 => 79800
  | 11 => 86100
  | 12 => 92400
  | 13 => 98800
  | 14 => 105200
  | 15 => 111800
  | 16 => 118400
  | _ => L

set_option maxRecDepth 10000 in
theorem all_cardinality_limits : ∀ j : Fin 13,
    let k := j.val+4
    let l := firstLimit k
    1000000*(rootN k l)*(2*l-1) < 449*(rootD k l)*(l-1) := by decide +kernel

private def blocks : List Nat := [2,3,5,7,11,17,29,59]
private def remaining (q : Nat) : Bool :=
  decide (2223 ≤ q) && decide (q < L) && (q % 3 == 1) && !blocks.any (fun d => q%d == 0)
def priorityList : List Nat := [3967,8191,19423,37633,63487,79873]
private def marker (i : Fin 3) := if i.val=0 then 1 else if i.val=1 then 13313 else 39937
private def smallTop (a b c : Bool) :=
  (if a then 31 else 1)*(if b then 223 else 1)*(if c then 607 else 1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem enumerate_minimum : ∀ v : Fin 17, ∀ e : Fin 3, ∀ a b c : Bool,
    let q := 2^v.val * smallTop a b c * marker e - 1
    (!remaining q || priorityList.contains q) = true := by decide +kernel

#print axioms edge_bound
#print axioms geometric_four
#print axioms impossible_partition
#print axioms enumerate_minimum
end E1052SimpleMinimum
