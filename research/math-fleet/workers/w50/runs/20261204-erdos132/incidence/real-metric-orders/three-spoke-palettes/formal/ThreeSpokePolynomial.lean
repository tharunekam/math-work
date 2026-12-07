import ThreeSpokeProfiles

namespace Erdos132.ThreeSpokePolynomial
open Erdos132.ThreeSpokeProfiles

abbrev Tape := List ℤ

def value (t : ℝ) : Tape→ℝ
  | [] => 0
  | a::as => (a:ℝ)+t*value t as

def add : Tape→Tape→Tape
  | [], b => b
  | a::as, [] => a::as
  | a::as, b::bs => (a+b)::add as bs

def smul (n : ℤ) (a : Tape) := a.map (fun k => n*k)

def mul : Tape→Tape→Tape
  | [],_ => []
  | a::as,b => add (smul a b) (0::mul as b)

/-- Keep the exact polynomial while removing trailing zeros. -/
def strip : Tape→Tape
  | [] => []
  | a::as =>
    match strip as with
    | [] => if a=0 then [] else [a]
    | b::bs => a::b::bs

def shift (n : ℕ) (p : Tape) : Tape := List.replicate n 0 ++ p

theorem value_add (t : ℝ) (p q : Tape) : value t (add p q)=value t p+value t q := by
  induction p generalizing q with
  | nil => simp [add,value]
  | cons a as ih =>
    cases q with
    | nil => simp [add,value]
    | cons b bs =>
      simp only [add,value,ih,Int.cast_add]
      ring

theorem value_smul (t : ℝ) (n : ℤ) (p : Tape) :
    value t (smul n p)=(n:ℝ)*value t p := by
  induction p with
  | nil => simp [smul,value]
  | cons a as ih =>
    change ((n*a:ℤ):ℝ)+t*value t (smul n as)=(n:ℝ)*((a:ℝ)+t*value t as)
    rw [ih,Int.cast_mul]
    ring

theorem value_mul (t : ℝ) (p q : Tape) : value t (mul p q)=value t p*value t q := by
  induction p with
  | nil => simp [mul,value]
  | cons a as ih =>
    simp only [mul,value_add,value_smul,value,Int.cast_zero,zero_add,ih]
    ring

theorem value_strip (t : ℝ) (p : Tape) : value t (strip p)=value t p := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    cases h : strip as with
    | nil =>
      rw [h] at ih
      by_cases e : a=0
      · simp [strip,h,e,value,←ih]
      · simp [strip,h,e,value,←ih]
    | cons b bs =>
      rw [h] at ih
      change value t (match strip as with | [] => if a=0 then [] else [a] | c::cs => a::c::cs)=_
      rw [h]
      change (a:ℝ)+t*value t (b::bs)=(a:ℝ)+t*value t as
      rw [ih]

theorem value_shift (t : ℝ) (n : ℕ) (p : Tape) :
    value t (shift n p)=t^n*value t p := by
  induction n with
  | zero => simp [shift]
  | succ n ih =>
    change value t (0::shift n p)=_
    rw [value,Int.cast_zero,zero_add,ih,pow_succ]
    ring

def compile : E→Tape
  | .num n => [n]
  | .indet => [0,1]
  | .sum a b => add (compile a) (compile b)
  | .diff a b => add (compile a) (smul (-1) (compile b))
  | .prod a b => mul (compile a) (compile b)

theorem value_compile (t : ℝ) (e : E) : value t (compile e)=e.atReal t := by
  induction e with
  | num n => simp [compile,value,E.atReal]
  | indet => simp [compile,value,E.atReal]
  | sum a b ha hb => rw [compile,value_add,ha,hb]; rfl
  | diff a b ha hb => simp [compile,value_add,value_smul,ha,hb,E.atReal,sub_eq_add_neg]
  | prod a b ha hb => rw [compile,value_mul,ha,hb]; rfl

def nonzeroConstant : Tape→Bool
  | [c] => decide (c≠0)
  | _ => false

theorem constant_excludes (t : ℝ) (p : Tape) (ok : nonzeroConstant p=true) :
    value t p≠0 := by
  cases p with
  | nil => simp [nonzeroConstant] at ok
  | cons a as =>
    cases as with
    | nil =>
      have ne : a≠0 := of_decide_eq_true ok
      simpa [value] using (show (a:ℝ)≠0 by exact_mod_cast ne)
    | cons b bs => simp [nonzeroConstant] at ok

/-- A single fraction-free Euclidean cancellation. The two input tapes
need only vanish at the same real point to make the remainder vanish. -/
def remainderStep (p q : Tape) : Tape :=
  add (smul (q.getLast?.getD 0) p)
    (smul (-(p.getLast?.getD 0)) (shift (p.length-q.length) q))

theorem remainder_zero {t : ℝ} {p q : Tape} (hp : value t p=0) (hq : value t q=0) :
    value t (remainderStep p q)=0 := by
  simp [remainderStep,value_add,value_smul,value_shift,hp,hq]

/-- One-sided exact rejection of a common real root. Exhausted fuel gives
no rejection, so the soundness proof requires no degree or termination
estimate for a particular input. -/
def excludes : ℕ→Tape→Tape→Bool
  | 0,_,_ => false
  | n+1,p,q =>
    let a := strip p
    let b := strip q
    if nonzeroConstant a || nonzeroConstant b then true
    else if a.isEmpty || b.isEmpty then false
    else if a.length<b.length then excludes n b a
    else excludes n (remainderStep a b) b

theorem excludes_sound (fuel : ℕ) {t : ℝ} (p q : Tape)
    (hp : value t p=0) (hq : value t q=0) : excludes fuel p q=false := by
  induction fuel generalizing p q with
  | zero => rfl
  | succ n ih =>
    have a := (value_strip t p).trans hp
    have b := (value_strip t q).trans hq
    have ca : nonzeroConstant (strip p)=false := Bool.eq_false_iff.mpr
      (fun h => (constant_excludes t _ h) a)
    have cb : nonzeroConstant (strip q)=false := Bool.eq_false_iff.mpr
      (fun h => (constant_excludes t _ h) b)
    simp only [excludes,ca,cb,Bool.false_or,Bool.false_eq_true,if_false]
    split
    · rfl
    · split
      · exact ih _ _ b a
      · exact ih _ _ (remainder_zero a b) b

/-- Substitute 1+X, solely for the strictly positive-root sign test. -/
def atOne : Tape→Tape
  | [] => []
  | c::cs => add [c] (mul [1,1] (atOne cs))

theorem value_atOne (t : ℝ) (p : Tape) : value t (atOne p)=value (1+t) p := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    simp only [atOne,value_add,value_mul,value,Int.cast_one,Int.cast_zero,mul_zero,add_zero,
      mul_one,ih]

#print axioms value_compile
#print axioms excludes_sound
#print axioms value_atOne
end Erdos132.ThreeSpokePolynomial
