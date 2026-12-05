prelude
import Init.Omega
import Init.Data.Int.Lemmas

namespace Rule30Motif

def bit : Bool → Int | true => 1 | false => 0
def sign (b : Bool) : Int := 2*bit b-1

/-- Score the spatial patterns 01* positively and 000, 101 negatively. -/
def motif (l c r : Bool) : Int :=
  if !l && c then 1 else if !c && (l == r) then -1 else 0

def total (value : Nat → Int) : Nat → Int
  | 0 => 0
  | t+1 => total value t+value t

theorem local_balance (l c r : Bool) :
    motif l c r = sign c+bit (l ^^ (c || r))-bit c := by
  cases l <;> cases c <;> cases r <;> decide

/-- The temporal discrepancy and the imbalance of three spatial motifs differ
only by the two endpoints of the observed central trace. -/
theorem orbit_balance (state : Nat → Int → Bool)
    (step : ∀ t i, state (t+1) i=(state t (i-1) ^^ (state t i || state t (i+1))))
    (i : Int) (n : Nat) :
    total (fun t => motif (state t (i-1)) (state t i) (state t (i+1))) n =
      total (fun t => sign (state t i)) n+bit (state n i)-bit (state 0 i) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total]
    rw [ih,local_balance,←step]
    omega

def Sublinear (f : Nat → Int) : Prop :=
  ∀ k : Nat, 1≤k → ∃ m : Nat, ∀ n : Nat, m≤n →
    -(n:Int)≤(k:Int)*f n ∧ (k:Int)*f n≤n

theorem transport (f g : Nat → Int) (close : ∀ n, -1≤g n-f n ∧ g n-f n≤1)
    (decay : Sublinear f) : Sublinear g := by
  intro k hk
  obtain ⟨m,bound⟩ := decay (k+k) (by omega)
  refine ⟨m+(k+k),?_⟩
  intro n hn
  have a := bound n (by omega)
  have kp : (0:Int)≤(k:Int) := by omega
  have u := Int.mul_le_mul_of_nonneg_left (close n).2 kp
  have l := Int.mul_le_mul_of_nonneg_left (close n).1 kp
  simp only [Int.mul_sub,Int.mul_one,Int.mul_neg] at u l
  simp only [Int.natCast_add,Int.add_mul] at a
  omega

theorem motif_iff (state : Nat → Int → Bool)
    (step : ∀ t i, state (t+1) i=(state t (i-1) ^^ (state t i || state t (i+1)))) (i : Int) :
    Sublinear (total (fun t => sign (state t i))) ↔
    Sublinear (total (fun t => motif (state t (i-1)) (state t i) (state t (i+1)))) := by
  let A := total (fun t => sign (state t i))
  let M := total (fun t => motif (state t (i-1)) (state t i) (state t (i+1)))
  have e (n) : M n=A n+bit (state n i)-bit (state 0 i) := orbit_balance state step i n
  have close (n) : -1≤M n-A n ∧ M n-A n≤1 := by
    rw [e]
    cases state n i <;> cases state 0 i <;> simp [bit] <;> omega
  exact ⟨transport A M close,transport M A (fun n => by have h:=close n; omega)⟩

end Rule30Motif

#print axioms Rule30Motif.local_balance
#print axioms Rule30Motif.orbit_balance
#print axioms Rule30Motif.transport
#print axioms Rule30Motif.motif_iff
