prelude
import Support26407BCDEBeyondExactExponents

namespace Support26407BCDEBeyondExactPhysical
open Support26407PredecessorForcing Repeated41TailEulerOvershoot

private theorem num_pos (V : List Nat) : 0 < numerator V := by
  induction V with
  | nil => decide
  | cons p ps ih => exact Nat.mul_pos (Nat.succ_pos p) ih

/-- A bounded computation of the binary exceptional exponent for a complete list. -/
def binaryExponent (V : List Nat) : Option Nat :=
  let N := numerator V
  (List.range (N.log2+1)).find? (fun k => decide (2^k ∣ N ∧ ¬2^(k+1) ∣ N))

theorem determines_binary {V : List Nat} {a b seed : Nat} (h : Support V (2^a) (41^b) seed) :
    binaryExponent V = some a := by
  have power := Support26407BCDEBeyondExactBinary.exact_binary h
  have pos := num_pos V
  have lim := (Nat.le_log2 (Nat.ne_of_gt pos)).mpr (Nat.le_of_dvd pos power.1)
  cases found : binaryExponent V with
  | none =>
    unfold binaryExponent at found
    have hx := List.find?_eq_none.mp found a (List.mem_range.mpr (by omega))
    exact (hx (decide_eq_true power)).elim
  | some k =>
    unfold binaryExponent at found
    have predicate : decide (2^k ∣ numerator V ∧ ¬2^(k+1) ∣ numerator V) = true :=
      List.find?_some (p := fun j => decide (2^j ∣ numerator V ∧ ¬2^(j+1) ∣ numerator V)) found
    have good := of_decide_eq_true predicate
    rw [Support26407BCDEBeyondExactExponents.order_unique good power]

/-- With the binary power fixed, the balance is coefficient * v = constant. -/
def constant (V : List Nat) (a : Nat) := (2^a+1)*numerator V

def coefficient (V : List Nat) (a : Nat) := 2*2^a*V.prod - constant V a

theorem linear_balance {V : List Nat} {a v : Nat}
    (h : (2^a+1)*(v+1)*numerator V = 2*2^a*v*V.prod) :
    coefficient V a*v = constant V a := by
  have expanded : 2*2^a*V.prod*v = constant V a*v + constant V a := by
    calc
      _ = (2^a+1)*(v+1)*numerator V := by rw [h]; ac_rfl
      _ = constant V a*(v+1) := by unfold constant; ac_rfl
      _ = _ := by rw [Nat.mul_add, Nat.mul_one]
  unfold coefficient
  rw [Nat.sub_mul, expanded]
  omega

theorem determines_other {V : List Nat} {a v seed : Nat} (h : Support V (2^a) v seed) :
    0 < coefficient V a ∧ coefficient V a ∣ constant V a ∧
      v = constant V a / coefficient V a := by
  have eq := linear_balance h.balance
  have p : 0 < constant V a := Nat.mul_pos (Nat.succ_pos _) (num_pos V)
  have nonzero : coefficient V a ≠ 0 := by
    intro z
    rw [z, Nat.zero_mul] at eq
    omega
  exact ⟨Nat.pos_of_ne_zero nonzero, ⟨v,eq.symm⟩, Nat.eq_div_of_mul_eq_right nonzero eq⟩

/-- A failed divisibility test excludes every ordering of this ordinary support. -/
theorem reject {V K : List Nat} {a b seed k : Nat} (perm : V.Perm K)
    (power : 2^k ∣ numerator K ∧ ¬ 2^(k+1) ∣ numerator K)
    (failed : ¬coefficient K k ∣ constant K k) : ¬Support V (2^a) (41^b) seed := by
  intro h
  have hp : numerator V = numerator K := (perm.map (·+1)).prod_nat
  have actual := Support26407BCDEBeyondExactBinary.exact_binary h
  rw [hp] at actual
  have id := Support26407BCDEBeyondExactExponents.order_unique actual power
  subst k
  have dv := (determines_other h).2.1
  unfold coefficient constant at dv failed
  rw [hp,perm.prod_nat] at dv
  exact failed dv

#print axioms determines_binary
#print axioms determines_other
#print axioms reject
end Support26407BCDEBeyondExactPhysical
