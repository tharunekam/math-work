module
public import ZeroRank
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section
namespace A154258.Gaps

variable {K ι : Type*} [Field K]

def evalTerms (xs : List ι) (base weight : ι → K) (n : Nat) : K :=
  (xs.map (fun x => weight x * (base x)^n)).sum

theorem evalTerms_cons (x : ι) (xs : List ι) (b w : ι → K) (n : Nat) :
    evalTerms (x::xs) b w n = w x * (b x)^n + evalTerms xs b w n := by
  simp [evalTerms]

theorem evalTerms_step (xs : List ι) (base w : ι → K) (b : K) (n : Nat) :
    evalTerms xs base w (n+1) =
      b * evalTerms xs base w n + evalTerms xs base (fun x => w x * (base x-b)) n := by
  induction xs with
  | nil => simp [evalTerms]
  | cons x xs ih =>
    simp only [evalTerms_cons,pow_succ]
    rw [ih]
    ring

theorem evalTerms_zeroRank (xs : List ι) (base : ι → K)
    (nonzero : ∀ x ∈ xs, base x ≠ 0) (w : ι → K) :
    ZeroRank xs.length (evalTerms xs base w) := by
  induction xs generalizing w with
  | nil => exact ZeroRank.zero (fun _ => by simp [evalTerms])
  | cons b xs ih =>
    have hb : base b ≠ 0 := nonzero b (by simp)
    let v := fun x => w x * (base x-base b)
    have evolve (n : Nat) : evalTerms (b::xs) base w (n+1) =
        base b * evalTerms (b::xs) base w n + evalTerms xs base v n := by
      simp only [evalTerms_cons,pow_succ]
      rw [evalTerms_step xs base w (base b) n]
      dsimp [v]
      ring
    have rest : ∀ x ∈ xs, base x ≠ 0 := fun x hx => nonzero x (List.mem_cons_of_mem _ hx)
    apply ZeroRank.step (g := evalTerms xs base v) (ih rest v)
    · intro n hn hn'
      have eqn := evolve n
      rw [hn,hn',mul_zero,zero_add] at eqn
      exact eqn.symm
    · intro n h
      rw [evolve n,h,add_zero,mul_eq_zero]
      simp [hb]

theorem exponential_escape {xs : List ι} (base w : ι → K) (nz : ∀ x ∈ xs, base x ≠ 0)
    (seed : ∃ j, evalTerms xs base w j ≠ 0) (a : Nat) :
    ∃ i < xs.length, evalTerms xs base w (a+i) ≠ 0 :=
  (evalTerms_zeroRank xs base nz w).escape_in_every_interval seed a

end A154258.Gaps
#print axioms A154258.Gaps.exponential_escape
