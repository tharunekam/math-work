import W51BooleanDegree

namespace W51.PhaseDegree
open W51.BooleanDegree (Signal Degree diff delta add)

def sample (b start : Nat) (f : Signal) (t : Nat) := f (start+b*t)
def Bounded (b d : Nat) (f : Signal) := ∀ start, Degree d (sample b start f)
def Repeats (b r : Nat) (f : Signal) := ∀ t, f (t+b*2^r)=f t

private theorem diff_sum (k : Nat) (f g : Signal) : diff k (add f g)=add (diff k f) (diff k g) := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    have linear : delta (add f g)=add (delta f) (delta g) := by
      funext t
      change xor (xor (f (t+1)) (g (t+1))) (xor (f t) (g t)) =
        xor (xor (f (t+1)) (f t)) (xor (g (t+1)) (g t))
      cases f (t+1) <;> cases g (t+1) <;> cases f t <;> cases g t <;> rfl
    exact (congrArg (diff k) linear).trans (ih (delta f) (delta g))

private theorem sum_degree {f g : Signal} (d : Nat) (h : Degree d f) (k : Degree d g) :
    Degree d (add f g) := by
  intro t
  rw [diff_sum]
  change xor (diff (d+1) f t) (diff (d+1) g t)=false
  rw [h,k] <;> rfl

theorem weaken {b d e : Nat} {f : Signal} (h : Bounded b d f) (de : d≤e) :
    Bounded b e f := fun start => W51.BooleanDegree.weaken (h start) de

theorem of_period {b r : Nat} {f : Signal} (h : Repeats b r f) :
    Bounded b (2^r-1) f := by
  intro start
  apply W51.BooleanDegree.of_period
  intro t
  simp only [sample,Nat.mul_add]
  rw [←Nat.add_assoc,h]

theorem to_period {b d : Nat} {f : Signal} (r : Nat) (h : Bounded b d f) (small : d<2^r) :
    Repeats b r f := by
  intro t
  have z := W51.BooleanDegree.to_period r (h t) small 0
  simpa only [sample,Nat.zero_add,Nat.mul_zero,Nat.add_zero] using z

theorem disjunction {b d e : Nat} {f g : Signal} (hf : Bounded b d f) (hg : Bounded b e g) :
    Bounded b (d+e) (fun t => f t || g t) := fun start =>
  W51.BooleanDegree.disjunction (hf start) (hg start)

private def span (b start len : Nat) (x : Signal) (t : Nat) :=
  xor (x (start+b*t+len)) (x (start+b*t))

/-- A length-len displacement on any fixed phase is a finite xor of
translated forcing terms, so its degree does not grow with len. -/
theorem span_degree {b d : Nat} {x g : Signal}
    (step : ∀ t, x (t+1)=xor (x t) (g t)) (h : Bounded b d g)
    (start len : Nat) : Degree d (span b start len x) := by
  induction len with
  | zero =>
    have z : span b start 0 x=fun _ => false := by
      funext t
      change xor (x (start+b*t)) (x (start+b*t))=false
      cases x (start+b*t) <;> rfl
    rw [z]
    apply W51.BooleanDegree.weaken (a:=0) (b:=d) _ (Nat.zero_le _)
    intro t
    rfl
  | succ len ih =>
    have z : span b start (len+1) x=add (span b start len x) (sample b (start+len) g) := by
      funext t
      change xor (x (start+b*t+len+1)) (x (start+b*t)) =
        xor (xor (x (start+b*t+len)) (x (start+b*t))) (g (start+len+b*t))
      rw [step (start+b*t+len),show start+len+b*t=start+b*t+len by omega]
      cases x (start+b*t+len) <;> cases x (start+b*t) <;> cases g (start+b*t+len) <;> rfl
    rw [z]
    exact sum_degree d ih (h (start+len))

/-- This integration rule holds separately on every residue with any step
b, including odd steps. The hypothesis is the original one-tick recurrence. -/
theorem integral {b d : Nat} {x g : Signal}
    (step : ∀ t, x (t+1)=xor (x t) (g t)) (h : Bounded b d g) :
    Bounded b (d+1) x := by
  intro start
  apply W51.BooleanDegree.integral (g:=span b start b x)
  · intro t
    simp only [sample,span,Nat.mul_succ,←Nat.add_assoc]
    cases x (start+b*t+b) <;> cases x (start+b*t) <;> rfl
  · exact span_degree step h start b

#print axioms of_period
#print axioms to_period
#print axioms disjunction
#print axioms integral
end W51.PhaseDegree
