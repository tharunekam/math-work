prelude
import Init.Omega
import Init.Data.Int.Pow
import Init.Data.Bool

namespace Erdos77Binary

/-- Coordinates of the binary vector space, represented as nested products. -/
def Cube : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Cube n

def origin : (n : Nat) → Cube n
  | 0 => ()
  | n+1 => (false, origin n)

def dot : (n : Nat) → Cube n → Cube n → Bool
  | 0, _, _ => false
  | n+1, (p,u), (q,v) => (p && q) ^^ dot n u v

def add : (n : Nat) → Cube n → Cube n → Cube n
  | 0, _, _ => ()
  | n+1, (p,u), (q,v) => (p ^^ q, add n u v)

/-- Sum a function once per vector, in the two coordinate half-cubes. -/
def total : (n : Nat) → (Cube n → Int) → Int
  | 0, f => f ()
  | n+1, f => total n (fun x => f (false,x)) + total n (fun x => f (true,x))

private def sign : Bool → Int | false => 1 | true => -1

private def chi (n : Nat) (s : Bool) (u x : Cube n) : Int := sign (s ^^ dot n u x)

private theorem total_add (n : Nat) (f g : Cube n → Int) :
    total n (fun x => f x + g x) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total, ih]
    omega

private theorem total_scale (n : Nat) (c : Int) (f : Cube n → Int) :
    total n (fun x => c*f x) = c * total n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih, Int.mul_add]

theorem total_one (n : Nat) : total n (fun _ => 1) = (2:Int)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total, ih, Int.pow_succ]
    omega

theorem total_mono (n : Nat) {f g : Cube n → Int} (h : ∀ x, f x ≤ g x) :
    total n f ≤ total n g := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    exact Int.add_le_add (ih (fun x => h (false,x))) (ih (fun x => h (true,x)))

theorem dot_comm (n : Nat) (u v : Cube n) : dot n u v = dot n v u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases u with ⟨p,u⟩
    rcases v with ⟨q,v⟩
    simp only [dot, ih u v, Bool.and_comm p q]

private theorem dot_add (n : Nat) (u v x : Cube n) :
    dot n (add n u v) x = (dot n u x ^^ dot n v x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases u with ⟨p,u⟩
    rcases v with ⟨q,v⟩
    rcases x with ⟨z,x⟩
    simp only [dot, add, ih]
    cases p <;> cases q <;> cases z <;>
      cases dot n u x <;> cases dot n v x <;> rfl

private theorem add_ne_origin (n : Nat) {u v : Cube n} (h : u ≠ v) :
    add n u v ≠ origin n := by
  induction n with
  | zero => exact (h (by cases u; cases v; rfl)).elim
  | succ n ih =>
    rcases u with ⟨p,u⟩
    rcases v with ⟨q,v⟩
    intro hz
    have fst : (p ^^ q) = false := congrArg Prod.fst hz
    have snd : add n u v = origin n := congrArg Prod.snd hz
    have hp : p=q := by cases p <;> cases q <;> simp_all
    have hv : u=v := Classical.byContradiction (fun hn => ih hn snd)
    cases hp
    cases hv
    exact h rfl

private theorem shifted (n : Nat) (u : Cube n) (x : Cube n) :
    chi n true u x = -1 * chi n false u x := by
  unfold chi
  cases dot n u x <;> rfl

/-- A nonzero binary linear form has zero total signed character, for either shift. -/
theorem total_character (n : Nat) (s : Bool) (u : Cube n) (hu : u ≠ origin n) :
    total n (chi n s u) = 0 := by
  have base : total n (chi n false u) = 0 := by
    induction n with
    | zero => exact (hu (by cases u; rfl)).elim
    | succ n ih =>
      rcases u with ⟨p,u⟩
      cases p
      · have h : u ≠ origin n := fun h => hu (congrArg (fun x => (false,x)) h)
        have ih' := ih u h
        have keep (q : Bool) (x : Cube n) :
            chi (n+1) false (false,u) (q,x) = chi n false u x := by simp [chi, dot]
        change total n (fun x => chi (n+1) false (false,u) (false,x)) +
          total n (fun x => chi (n+1) false (false,u) (true,x)) = 0
        rw [funext (keep false), funext (keep true), ih']
        rfl
      · have l (x : Cube n) : chi (n+1) false (true,u) (false,x) = chi n false u x := by
          simp [chi, dot]
        have r (x : Cube n) : chi (n+1) false (true,u) (true,x) = -1*chi n false u x := by
          simpa [chi, dot] using shifted n u x
        change total n (fun x => chi (n+1) false (true,u) (false,x)) +
          total n (fun x => chi (n+1) false (true,u) (true,x)) = 0
        rw [funext l, funext r, total_scale]
        omega
  cases s
  · exact base
  · rw [show chi n true u = (fun x => -1*chi n false u x) from funext (shifted n u), total_scale, base]
    rfl

def ind (s : Bool) (b : Bool) : Int := if s = b then 1 else 0

/-- Both values occur exactly half the time for a nonzero binary linear form. -/
theorem single_fiber (n : Nat) (u : Cube n) (hu : u ≠ origin n) (s : Bool) :
    2*total n (fun x => ind s (dot n u x)) = (2:Int)^n := by
  rw [←total_scale]
  have pi (x : Cube n) : 2*ind s (dot n u x) = 1+chi n s u x := by
    unfold ind chi
    cases s <;> cases dot n u x <;> rfl
  rw [show (fun x => 2*ind s (dot n u x)) = (fun x => 1+chi n s u x) from funext pi,
    total_add, total_one, total_character n s u hu, Int.add_zero]

def both (s t v w : Bool) : Int := if s=v ∧ t=w then 1 else 0

/-- Distinct nonzero masks have all four joint-value classes of size exactly 2^n/4. -/
theorem pair_fiber (n : Nat) (u v : Cube n) (hu : u ≠ origin n) (hv : v ≠ origin n)
    (hne : u ≠ v) (s t : Bool) :
    4*total n (fun x => both s t (dot n u x) (dot n v x)) = (2:Int)^n := by
  rw [←total_scale]
  have pi (x : Cube n) : 4*both s t (dot n u x) (dot n v x) =
      1+chi n s u x+chi n t v x+chi n (s ^^ t) (add n u v) x := by
    unfold both chi
    rw [dot_add]
    cases s <;> cases t <;> cases dot n u x <;> cases dot n v x <;> rfl
  rw [show (fun x => 4*both s t (dot n u x) (dot n v x)) =
        (fun x => 1+chi n s u x+chi n t v x+chi n (s ^^ t) (add n u v) x) from funext pi,
    total_add, total_add, total_add, total_one, total_character n s u hu,
    total_character n t v hv, total_character n (s ^^ t) (add n u v) (add_ne_origin n hne)]
  rfl

end Erdos77Binary

#print axioms Erdos77Binary.dot_comm
#print axioms Erdos77Binary.total_character
#print axioms Erdos77Binary.single_fiber
#print axioms Erdos77Binary.pair_fiber
