import Std

/-! Boolean finite-difference degree on nonnegative time. These lemmas use
pointwise xor as addition and conjunction as multiplication over the field
of two elements. No choice of time origin or periodic extension is required. -/
namespace W51.BooleanDegree

abbrev Signal := Nat → Bool
def add (f g : Signal) (t : Nat) := xor (f t) (g t)
def mul (f g : Signal) (t : Nat) := f t && g t
def shift (s : Nat) (f : Signal) (t : Nat) := f (t+s)
def delta (f : Signal) (t : Nat) := xor (f (t+1)) (f t)

def diff : Nat → Signal → Signal
  | 0, f => f
  | k+1, f => diff k (delta f)

/-- All (d+1)-st forward differences vanish. -/
def Degree (d : Nat) (f : Signal) : Prop := ∀ t, diff (d+1) f t=false

private theorem delta_add (f g : Signal) : delta (add f g)=add (delta f) (delta g) := by
  funext t
  change xor (xor (f (t+1)) (g (t+1))) (xor (f t) (g t)) =
    xor (xor (f (t+1)) (f t)) (xor (g (t+1)) (g t))
  cases f (t+1) <;> cases g (t+1) <;> cases f t <;> cases g t <;> rfl

private theorem delta_mul (f g : Signal) :
    delta (mul f g)=add (mul (delta f) (shift 1 g)) (mul f (delta g)) := by
  funext t
  change xor (f (t+1) && g (t+1)) (f t && g t) =
    xor (xor (f (t+1)) (f t) && g (t+1)) (f t && xor (g (t+1)) (g t))
  cases f (t+1) <;> cases g (t+1) <;> cases f t <;> cases g t <;> rfl

private theorem delta_shift (f : Signal) (s : Nat) : delta (shift s f)=shift s (delta f) := by
  funext t
  change xor (f (t+1+s)) (f (t+s)) = xor (f (t+s+1)) (f (t+s))
  rw [show t+1+s=t+s+1 by omega]

theorem diff_comp (a b : Nat) (f : Signal) : diff (a+b) f=diff a (diff b f) := by
  induction b generalizing f with
  | zero => rfl
  | succ b ih => exact ih (delta f)

private theorem diff_add (k : Nat) (f g : Signal) : diff k (add f g)=add (diff k f) (diff k g) := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih => exact (congrArg (diff k) (delta_add f g)).trans (ih (delta f) (delta g))

private theorem diff_shift (k s : Nat) (f : Signal) : diff k (shift s f)=shift s (diff k f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => exact (congrArg (diff k) (delta_shift f s)).trans (ih (delta f))

private theorem raise_one {d : Nat} {f : Signal} (h : Degree d f) : Degree (d+1) f := by
  intro t
  rw [show d+1+1=1+(d+1) by omega,diff_comp]
  change xor (diff (d+1) f (t+1)) (diff (d+1) f t)=false
  rw [h,h] <;> rfl

theorem weaken {a b : Nat} {f : Signal} (h : Degree a f) (bound : a≤b) : Degree b f := by
  have every (k : Nat) : Degree (a+k) f := by
    induction k with
    | zero => exact h
    | succ k ih => exact raise_one ih
  simpa only [show a+(b-a)=b by omega] using every (b-a)

private theorem add_degree {d : Nat} {f g : Signal} (h : Degree d f) (k : Degree d g) :
    Degree d (add f g) := by
  intro t
  rw [diff_add]
  change xor (diff (d+1) f t) (diff (d+1) g t)=false
  rw [h,k] <;> rfl

private theorem shifted {d : Nat} {f : Signal} (h : Degree d f) (s : Nat) : Degree d (shift s f) := by
  intro t
  rw [diff_shift]
  exact h (t+s)

private theorem xor_zero : ∀ a b : Bool, xor a b=false → a=b := by decide

private theorem constant_of_zero {f : Signal} (h : Degree 0 f) : ∀ t, f t=f 0 := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    have z := h t
    change xor (f (t+1)) (f t)=false at z
    exact (xor_zero _ _ z).trans ih

private theorem constant (b : Bool) (d : Nat) : Degree d (fun _ => b) :=
  weaken (a:=0) (by intro t; cases b <;> rfl) (Nat.zero_le _)

private theorem zero_left {b : Nat} {f g : Signal} (h : Degree 0 f) (k : Degree b g) :
    Degree b (mul f g) := by
  have same := constant_of_zero h
  cases z : f 0 with
  | false =>
    have e : mul f g=fun _ => false := by
      funext t
      simp only [mul,same t,z,Bool.false_and]
    rw [e]
    exact constant false b
  | true =>
    have e : mul f g=g := by
      funext t
      simp only [mul,same t,z,Bool.true_and]
    rw [e]
    exact k

theorem product (a b : Nat) (f g : Signal)
    (h : Degree a f) (k : Degree b g) : Degree (a+b) (mul f g) := by
  cases a with
  | zero => simpa only [Nat.zero_add] using zero_left h k
  | succ a =>
    cases b with
    | zero =>
      have e : mul f g=mul g f := by funext t; exact Bool.and_comm _ _
      rw [Nat.add_zero,e]
      exact zero_left k h
    | succ b =>
      rw [show (a+1)+(b+1)=(a+(b+1))+1 by omega]
      change Degree (a+(b+1)) (delta (mul f g))
      rw [delta_mul]
      apply add_degree
      · exact product a (b+1) (delta f) (shift 1 g) h (shifted k 1)
      · have lower := product (a+1) b f (delta g) h k
        simpa only [Nat.succ_add,Nat.add_succ] using lower
termination_by a+b
decreasing_by all_goals omega

theorem disjunction {a b : Nat} {f g : Signal} (h : Degree a f) (k : Degree b g) :
    Degree (a+b) (fun t => f t || g t) := by
  have e : (fun t => f t || g t)=add (add f g) (mul f g) := by
    funext t
    change (f t || g t)=xor (xor (f t) (g t)) (f t && g t)
    cases f t <;> cases g t <;> rfl
  rw [e]
  exact add_degree (add_degree (weaken h (by omega)) (weaken k (by omega))) (product a b f g h k)

theorem integral {d : Nat} {x g : Signal}
    (step : ∀ t, x (t+1)=xor (x t) (g t)) (h : Degree d g) : Degree (d+1) x := by
  have e : delta x=g := by
    funext t
    rw [delta,step]
    cases x t <;> cases g t <;> rfl
  change Degree d (delta x)
  rw [e]
  exact h

theorem dyadic_difference (r : Nat) (f : Signal) (t : Nat) :
    diff (2^r) f t=xor (f (t+2^r)) (f t) := by
  induction r generalizing f t with
  | zero => rfl
  | succ r ih =>
    let P := 2^r
    have twice : 2^(r+1)=P+P := by dsimp [P]; rw [Nat.pow_succ]; omega
    rw [twice,diff_comp]
    change diff (2^r) (diff (2^r) f) t=_
    rw [ih (diff (2^r) f) t,ih f (t+2^r),ih f t]
    change xor (xor (f (t+2^r+2^r)) (f (t+2^r))) (xor (f (t+2^r)) (f t))=_
    rw [Nat.add_assoc]
    change xor (xor (f (t+(P+P))) (f (t+P))) (xor (f (t+P)) (f t)) =
      xor (f (t+(P+P))) (f t)
    cases f (t+(P+P)) <;> cases f (t+P) <;> cases f t <;> rfl

theorem of_period {f : Signal} (r : Nat) (h : ∀ t, f (t+2^r)=f t) : Degree (2^r-1) f := by
  intro t
  have positive : 0<2^r := Nat.two_pow_pos _
  rw [show 2^r-1+1=2^r by omega,dyadic_difference,h]
  cases f t <;> rfl

theorem to_period {f : Signal} {d : Nat} (r : Nat) (h : Degree d f) (small : d<2^r) :
    ∀ t, f (t+2^r)=f t := by
  have high := weaken h (show d≤2^r-1 by omega)
  intro t
  have z := high t
  rw [show 2^r-1+1=2^r by omega,dyadic_difference] at z
  exact xor_zero _ _ z

#print axioms product
#print axioms disjunction
#print axioms integral
#print axioms dyadic_difference
#print axioms of_period
#print axioms to_period
end W51.BooleanDegree
