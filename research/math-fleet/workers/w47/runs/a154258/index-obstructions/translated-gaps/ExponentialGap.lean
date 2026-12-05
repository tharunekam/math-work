module
public import ZeroRank
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section
namespace A154258.Gaps

variable {K : Type*} [Field K]

def expSum (bases : List K) (weight : K → K) (n : Nat) : K :=
  (bases.map (fun x => weight x * x^n)).sum

theorem expSum_cons (x : K) (xs : List K) (w : K → K) (n : Nat) :
    expSum (x::xs) w n = w x * x^n + expSum xs w n := by
  simp [expSum]

theorem expSum_step (xs : List K) (b : K) (w : K → K) (n : Nat) :
    expSum xs w (n+1) = b * expSum xs w n + expSum xs (fun x => w x * (x-b)) n := by
  induction xs with
  | nil => simp [expSum]
  | cons x xs ih =>
    simp only [expSum_cons,pow_succ]
    rw [ih]
    ring

theorem expSum_zeroRank (xs : List K) (nonzero : ∀ x ∈ xs, x ≠ 0) (w : K → K) :
    ZeroRank xs.length (expSum xs w) := by
  induction xs generalizing w with
  | nil => exact ZeroRank.zero (fun _ => by simp [expSum])
  | cons b xs ih =>
    have hb : b ≠ 0 := nonzero b (by simp)
    let v := fun x => w x * (x-b)
    have rec (n : Nat) :
        expSum (b::xs) w (n+1) = b * expSum (b::xs) w n + expSum xs v n := by
      simp only [expSum_cons,pow_succ]
      rw [expSum_step xs b w n]
      dsimp [v]
      ring
    apply ZeroRank.step (g := expSum xs v) (ih (fun x hx => nonzero x (by simp [hx])) v)
    · intro n hn hn'
      have eqn := rec n
      rw [hn,hn',mul_zero,zero_add] at eqn
      exact eqn.symm
    · intro n h
      rw [rec n,h,add_zero,mul_eq_zero]
      simp [hb]

theorem exponential_escape {xs : List K} (nz : ∀ x ∈ xs, x ≠ 0) (w : K → K)
    (seed : ∃ j, expSum xs w j ≠ 0) (a : Nat) :
    ∃ i < xs.length, expSum xs w (a+i) ≠ 0 :=
  (expSum_zeroRank xs nz w).escape_in_every_interval seed a

end A154258.Gaps
#print axioms A154258.Gaps.exponential_escape
