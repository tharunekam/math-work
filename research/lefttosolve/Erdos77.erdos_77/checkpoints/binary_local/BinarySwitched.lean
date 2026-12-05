prelude
import BinaryBent
import BinaryTripleException

namespace Erdos77BinarySwitch

open Erdos77Binary

private def linear (n : Nat) (s : Bool) (u x : Cube n) : Int :=
  phase (s ^^ dot n u x)

private theorem linear_zero (n : Nat) (s : Bool) (u : Cube n) (hu : u ≠ origin n) :
    total n (linear n s u) = 0 := total_character n s u hu

private theorem sum_nonzero (n : Nat) {u v : Cube n} (h : u ≠ v) : add n u v ≠ origin n := by
  induction n with
  | zero => exact (h (by cases u; cases v; rfl)).elim
  | succ n ih =>
    rcases u with ⟨p,u⟩
    rcases v with ⟨q,v⟩
    intro hz
    have fst : (p ^^ q)=false := congrArg Prod.fst hz
    have snd : add n u v = origin n := congrArg Prod.snd hz
    have hp : p=q := by cases p <;> cases q <;> simp_all
    have hv : u=v := Classical.byContradiction (fun hn => ih hn snd)
    cases hp
    cases hv
    exact h rfl

def joint (s t w p q r : Bool) : Int := if s=p ∧ t=q ∧ w=r then 1 else 0

def row (t : Nat) (s : Bool) (u x : Cube (dim t)) : Int := phase s * character t u x

private theorem row_upper (t : Nat) (s : Bool) (u : Cube (dim t)) :
    total (dim t) (row t s u) ≤ (2:Int)^t := by
  have pos : 0 ≤ (2:Int)^t := Int.pow_nonneg (by decide)
  rcases walsh_two_values t s u with h|h <;> change total _ (fun x => phase s * character t u x) ≤ _
  all_goals omega

/-- Exact expansion into four quadratic Walsh coefficients and three zero linear coefficients. -/
theorem switched_raw_sum (t : Nat) (u v w : Cube (dim t))
    (huv : u≠v) (huw : u≠w) (hvw : v≠w) (a b c : Bool) :
    8*total (dim t) (fun x => joint a b c
      (quadratic t x ^^ dot (dim t) u x) (quadratic t x ^^ dot (dim t) v x)
      (quadratic t x ^^ dot (dim t) w x)) =
        (2:Int)^(dim t) + total (dim t) (row t a u) + total (dim t) (row t b v) +
        total (dim t) (row t c w) + total (dim t) (row t ((a ^^ b) ^^ c)
          (add (dim t) (add (dim t) u v) w)) := by
  let n := dim t
  have pt (x : Cube n) : 8*joint a b c
      (quadratic t x ^^ dot n u x) (quadratic t x ^^ dot n v x) (quadratic t x ^^ dot n w x) =
      1+row t a u x+row t b v x+row t c w x+
      linear n (a ^^ b) (add n u v) x+linear n (a ^^ c) (add n u w) x+
      linear n (b ^^ c) (add n v w) x+row t ((a ^^ b) ^^ c) (add n (add n u v) w) x := by
    unfold joint row character linear
    dsimp only [n]
    simp only [dot_xor]
    cases a <;> cases b <;> cases c <;> cases quadratic t x <;>
      cases dot (dim t) u x <;> cases dot (dim t) v x <;> cases dot (dim t) w x <;> rfl
  have h := congrArg (total n) (funext pt)
  simp only [sum_scale,sum_add,total_one,linear_zero n (a ^^ b) _ (sum_nonzero n huv),
    linear_zero n (a ^^ c) _ (sum_nonzero n huw),linear_zero n (b ^^ c) _ (sum_nonzero n hvw),
    Int.add_zero] at h
  exact h

/-- Uniform third-order upper bound on the entire binary cube, including additive triples. -/
theorem switched_raw_triple (t : Nat) (u v w : Cube (dim t))
    (huv : u≠v) (huw : u≠w) (hvw : v≠w) (a b c : Bool) :
    8*total (dim t) (fun x => joint a b c
      (quadratic t x ^^ dot (dim t) u x) (quadratic t x ^^ dot (dim t) v x)
      (quadratic t x ^^ dot (dim t) w x)) ≤ (2:Int)^(dim t)+4*(2:Int)^t := by
  let n := dim t
  have h := switched_raw_sum t u v w huv huw hvw a b c
  have h1:=row_upper t a u
  have h2:=row_upper t b v
  have h3:=row_upper t c w
  have h4:=row_upper t ((a ^^ b) ^^ c) (add n (add n u v) w)
  dsimp only [n] at h h4
  omega

private theorem cancel_color {p q d a : Bool} (h : ((p ^^ q) ^^ d) = a) : (a ^^ p) = (q ^^ d) := by
  subst a
  cases p <;> cases q <;> cases d <;> rfl

/-- The actual loopless graph on nonzero vertices has at most q/8 + √q/2
neighbors of any three prescribed colors at any distinct triple. -/
theorem switched_triple_neighbors (t : Nat) (u v w : Cube (dim t))
    (huv : u≠v) (huw : u≠w) (hvw : v≠w) (a b c : Bool) :
    8*mass (dim t) (fun x => Edge t a u x ∧ Edge t b v x ∧ Edge t c w x) ≤
      (2:Int)^(dim t)+4*(2:Int)^t := by
  let a' := a ^^ quadratic t u
  let b' := b ^^ quadratic t v
  let c' := c ^^ quadratic t w
  have le : mass (dim t) (fun x => Edge t a u x ∧ Edge t b v x ∧ Edge t c w x) ≤
      total (dim t) (fun x => joint a' b' c'
        (quadratic t x ^^ dot (dim t) u x) (quadratic t x ^^ dot (dim t) v x)
        (quadratic t x ^^ dot (dim t) w x)) := by
    apply total_mono
    intro x
    let P := Edge t a u x ∧ Edge t b v x ∧ Edge t c w x
    change (@ite Int P (Classical.propDecidable P) 1 0) ≤ _
    by_cases h : P
    · have one : joint a' b' c' (quadratic t x ^^ dot (dim t) u x)
          (quadratic t x ^^ dot (dim t) v x) (quadratic t x ^^ dot (dim t) w x) = 1 :=
        if_pos ⟨cancel_color h.1.2.2.2,cancel_color h.2.1.2.2.2,cancel_color h.2.2.2.2.2⟩
      rw [if_pos h,one]
      decide
    · rw [if_neg h]
      unfold joint
      split <;> decide
  have h := switched_raw_triple t u v w huv huw hvw a' b' c'
  omega

end Erdos77BinarySwitch

#print axioms Erdos77BinarySwitch.switched_raw_sum
#print axioms Erdos77BinarySwitch.switched_raw_triple
#print axioms Erdos77BinarySwitch.switched_triple_neighbors
