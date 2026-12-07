prelude
import Init.Data.List.Lemmas
import Init.Omega

namespace Erdos77PaleyTensor

def total (A : List Nat) (f : Nat → Nat) : Nat :=
  match A with
  | [] => 0
  | x::xs => f x + total xs f

theorem total_mono (A : List Nat) (f g : Nat → Nat)
    (h : ∀ x, x∈A → f x≤g x) : total A f≤total A g := by
  induction A with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (h x (List.Mem.head _)) (ih (fun y hy => h y (List.Mem.tail x hy)))

theorem total_zero (A : List Nat) : total A (fun _ => 0)=0 := by
  induction A with
  | nil => rfl
  | cons x xs ih => simp [total,ih]

theorem total_add (A : List Nat) (f g : Nat → Nat) :
    total A (fun v => f v+g v)=total A f+total A g := by
  induction A with
  | nil => rfl
  | cons x xs ih => simp only [total,ih]; omega

theorem total_scale (A : List Nat) (f : Nat → Nat) (c : Nat) :
    total A (fun v => c*f v)=c*total A f := by
  induction A with
  | nil => simp [total]
  | cons x xs ih => simp only [total,ih,Nat.mul_add]

theorem total_const (A : List Nat) (c : Nat) : total A (fun _ => c)=A.length*c := by
  induction A with
  | nil => simp [total]
  | cons x xs ih => simp only [total,ih,List.length_cons,Nat.succ_mul]; omega

theorem total_comm (A B : List Nat) (f : Nat → Nat → Nat) :
    total A (fun x => total B (f x))=total B (fun y => total A (fun x => f x y)) := by
  induction A with
  | nil => exact (total_zero B).symm
  | cons x xs ih =>
    change total B (f x)+total xs (fun v => total B (f v)) =
      total B (fun y => f x y+total xs (fun v => f v y))
    rw [total_add,ih]

/-- Sum point masses on O^s. Iteration order is immaterial. -/
def wordSum (O : List Nat) : Nat → (List Nat → Nat) → Nat
  | 0,f => f []
  | s+1,f => wordSum O s (fun tail => total O (fun v => f (v::tail)))

theorem word_mono (O : List Nat) (s : Nat) (f g : List Nat → Nat)
    (h : ∀ t,f t≤g t) : wordSum O s f≤wordSum O s g := by
  induction s generalizing f g with
  | zero => exact h []
  | succ s ih => exact ih _ _ (fun t => total_mono O _ _ (fun v _ => h (v::t)))

theorem word_scale (O : List Nat) (s : Nat) (f : List Nat → Nat) (c : Nat) :
    wordSum O s (fun t => c*f t)=c*wordSum O s f := by
  induction s generalizing f with
  | zero => rfl
  | succ s ih =>
    change wordSum O s (fun t => total O (fun v => c*f (v::t))) =
      c*wordSum O s (fun t => total O (fun v => f (v::t)))
    simpa only [total_scale] using ih (fun t => total O (fun v => f (v::t)))

theorem word_comm (O A : List Nat) (s : Nat) (f : Nat → List Nat → Nat) :
    wordSum O s (fun t => total A (fun i => f i t)) =
      total A (fun i => wordSum O s (f i)) := by
  induction s generalizing f with
  | zero => rfl
  | succ s ih =>
    change wordSum O s (fun t => total O (fun v => total A (fun i => f i (v::t)))) =
      total A (fun i => wordSum O s (fun t => total O (fun v => f i (v::t))))
    calc
      _ = wordSum O s (fun t => total A (fun i => total O (fun v => f i (v::t)))) :=
        congrArg (wordSum O s) (funext (fun t => total_comm O A (fun v i => f i (v::t))))
      _ = _ := ih (fun i t => total O (fun v => f i (v::t)))

end Erdos77PaleyTensor
#print axioms Erdos77PaleyTensor.word_scale
#print axioms Erdos77PaleyTensor.word_comm
