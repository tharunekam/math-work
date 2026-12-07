prelude
import Init.Data.Int.Pow
import RamseyIntegralOrthogonality

namespace Erdos77IntegralTensor

open Erdos77TripleEnergy Erdos77IntegralPacking

def Grid : Nat → Type
  | 0 => Unit
  | s+1 => Nat × Grid s

/-- Only labels 0 through 14 are summed in each coordinate. -/
def val : (s : Nat) → (Grid s → Int) → Int
  | 0, f => f ()
  | s+1, f => total 15 (fun i => val s (fun t => f (i,t)))

private theorem pos_total (n : Nat) (f : Nat → Int) (h : ∀ i, i<n → 0≤f i) : 0≤total n f := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih => exact Int.add_nonneg (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem val_pos (s : Nat) (f : Grid s → Int) (h : ∀ x, 0≤f x) : 0≤val s f := by
  induction s with
  | zero => exact h ()
  | succ s ih => exact pos_total 15 _ (fun i _ => ih _ (fun t => h (i,t)))

theorem val_add (s : Nat) (f g : Grid s → Int) :
    val s (fun x => f x+g x) = val s f+val s g := by
  induction s with
  | zero => rfl
  | succ s ih =>
    change total 15 (fun i => val s (fun t => f (i,t)+g (i,t))) = _
    simp only [ih, total_add]
    rfl

theorem val_scale (s : Nat) (c : Int) (f : Grid s → Int) :
    val s (fun x => c*f x) = c*val s f := by
  induction s with
  | zero => rfl
  | succ s ih =>
    change total 15 (fun i => val s (fun t => c*f (i,t))) = _
    simp only [ih, total_scale]
    rfl

def cube (s : Nat) : QuadSum (Grid s) where
  val := val s
  add := val_add s
  scale := val_scale s
  sq f := val_pos s _ (fun x => by
    simpa only [Int.pow_succ, Int.pow_zero, Int.one_mul] using Int.sq_nonneg (f x))

def prod : Nat → (Nat → Int) → Int
  | 0, _ => 1
  | s+1, f => f s * prod s f

theorem prod_congr {s : Nat} {f g : Nat → Int} (h : ∀ j, j<s → f j=g j) :
    prod s f=prod s g := by
  induction s with
  | zero => rfl
  | succ s ih => rw [prod,prod,h s (by omega),ih (fun j hj => h j (by omega))]

theorem prod_constant (s : Nat) (c : Int) : prod s (fun _ => c)=c^s := by
  induction s with
  | zero => exact (Int.pow_zero c).symm
  | succ s ih => rw [prod,ih,Int.pow_succ,Int.mul_comm]

theorem prod_zero_of_at (s j : Nat) (hj : j<s) (f : Nat → Int) (hz : f j=0) :
    prod s f=0 := by
  induction s with
  | zero => omega
  | succ s ih =>
    rw [prod]
    by_cases he : j=s
    · subst j; rw [hz,Int.zero_mul]
    · rw [ih (by omega),Int.mul_zero]

def tensor : (s : Nat) → (Nat → Nat → Int) → Grid s → Int
  | 0, _, _ => 1
  | s+1, a, (i,t) => a s i * tensor s a t

theorem tensor_dot (s : Nat) (a b : Nat → Nat → Int) :
    dot (cube s) (tensor s a) (tensor s b) =
      prod s (fun j => total 15 (fun i => a j i * b j i)) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    change total 15 (fun i => val s (fun t =>
      (a s i * tensor s a t) * (b s i * tensor s b t))) = _
    calc
      _ = total 15 (fun i => val s (fun t =>
          (a s i * b s i) * (tensor s a t * tensor s b t))) := by
        apply total_congr
        intro i _
        apply congrArg (val s)
        funext t
        ac_rfl
      _ = total 15 (fun i => (a s i*b s i) * dot (cube s) (tensor s a) (tensor s b)) := by
        apply total_congr
        intro i _
        exact val_scale s _ _
      _ = total 15 (fun i => dot (cube s) (tensor s a) (tensor s b) * (a s i*b s i)) :=
        total_congr (fun i _ => Int.mul_comm _ _)
      _ = _ := by rw [total_scale, ih, prod, Int.mul_comm]

end Erdos77IntegralTensor
#print axioms Erdos77IntegralTensor.val_pos
#print axioms Erdos77IntegralTensor.tensor_dot
