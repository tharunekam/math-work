import Mathlib

namespace Erdos132.CyclotomicTraceRecurrence

open Polynomial
open scoped Polynomial

variable {F : Type*} [Field F]

def traceValue (x : F) : ℕ → F
  | 0 => 2
  | 1 => x
  | n+2 => x*traceValue x (n+1)-traceValue x n

theorem trace_power (x : F) (xn : x≠0) : ∀n : ℕ,traceValue (x+x⁻¹) n=x^n+(x^n)⁻¹
  | 0 => by simp [traceValue] <;> ring
  | 1 => by simp [traceValue]
  | n+2 => by
    rw [traceValue,trace_power x xn (n+1),trace_power x xn n]
    simp only [pow_succ]
    field_simp [xn] <;> ring

noncomputable def walk (p u : F[X]) : ℕ → F[X]
  | 0 => C 2
  | 1 => p
  | n+2 => p*walk p u (n+1)-u*walk p u n

theorem walk_degree (p u : F[X]) (d : ℕ) (hp : p.natDegree≤d) (hu : u.natDegree≤2*d) :
    ∀n,(walk p u n).natDegree≤d*n
  | 0 => by simp [walk]
  | 1 => by simpa [walk] using hp
  | n+2 => by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_mul_le.trans (Nat.add_le_add hp (walk_degree p u d hp hu (n+1)))).trans ?_
      simp only [Nat.mul_succ] <;> omega
    · refine (natDegree_mul_le.trans (Nat.add_le_add hu (walk_degree p u d hp hu n))).trans ?_
      simp only [Nat.mul_succ,Nat.two_mul] <;> omega

noncomputable def line (a b : F) : F[X] := C a+C b*X
noncomputable def conic (a b c : F) : F[X] := C c+C a*X+C b*X^2

theorem line_degree (a b : F) : (line a b).natDegree≤1 := by
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · simp
  · exact (natDegree_mul_le.trans (by simp))

theorem conic_degree (a b c : F) : (conic a b c).natDegree≤2 := by
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (line_degree c a).trans (by decide)
  · exact (natDegree_mul_le.trans (by simp))

theorem line_bound (a b : F) (n : ℕ) : (walk (line a b) 1 n).natDegree≤n := by
  simpa using walk_degree (line a b) 1 1 (line_degree a b) (by simp) n

theorem conic_bound (a b c : F) (n : ℕ) : (walk (conic a b c) (X^2) n).natDegree≤2*n :=
  walk_degree (conic a b c) (X^2) 2 (conic_degree a b c) (by simp) n

theorem line_eval (a b x : F) : ∀n,(walk (line a b) 1 n).eval x=traceValue (a+b*x) n
  | 0 => by simp [walk,traceValue]
  | 1 => by simp [walk,traceValue,line]
  | n+2 => by
    simp only [walk,traceValue,eval_sub,eval_mul,eval_one,one_mul,line,eval_add,eval_C,eval_X]
    rw [show (walk (C a+C b*X) 1 (n+1)).eval x=_ from line_eval a b x (n+1),
        show (walk (C a+C b*X) 1 n).eval x=_ from line_eval a b x n]

theorem conic_eval (a b c x : F) (xn : x≠0) :
    ∀n,(walk (conic a b c) (X^2) n).eval x=x^n*traceValue (a+b*x+c/x) n
  | 0 => by simp [walk,traceValue]
  | 1 => by simp [walk,traceValue,conic] <;> field_simp [xn] <;> ring
  | n+2 => by
    change ((conic a b c)*walk (conic a b c) (X^2) (n+1)-(X^2)*walk (conic a b c) (X^2) n).eval x=_
    simp only [eval_sub,eval_mul,eval_pow,eval_X,conic_eval a b c x xn (n+1),conic_eval a b c x xn n]
    simp only [conic,eval_add,eval_mul,eval_C,eval_X,eval_pow,traceValue]
    rw [pow_succ x (n+1),pow_succ x n]
    field_simp [xn] <;> ring

private theorem line_step (a b : F) (p : F[X]) (n : ℕ) :
    (line a b*p).coeff (n+1)=a*p.coeff (n+1)+b*p.coeff n := by
  simp only [line,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_mul]

theorem line_coeff (a b : F) : ∀n : ℕ,
    (walk (line a b) 1 (n+1)).coeff (n+1)=b^(n+1) ∧
    (walk (line a b) 1 (n+1)).coeff n=((n+1:ℕ):F)*a*b^n
  | 0 => by simp [walk,line,coeff_add,coeff_C_mul_X]
  | n+1 => by
    let p := walk (line a b) 1 (n+1)
    let prev := walk (line a b) 1 n
    obtain ⟨high,next⟩ := line_coeff a b n
    have pz : p.coeff (n+2)=0 := coeff_eq_zero_of_natDegree_lt (by have := line_bound a b (n+1);dsimp [p];omega)
    have h1 : prev.coeff (n+1)=0 := coeff_eq_zero_of_natDegree_lt (by have := line_bound a b n;dsimp [prev];omega)
    have h2 : prev.coeff (n+2)=0 := coeff_eq_zero_of_natDegree_lt (by have := line_bound a b n;dsimp [prev];omega)
    change p.coeff (n+1)=b^(n+1) at high
    change p.coeff n=((n+1:ℕ):F)*a*b^n at next
    change ((line a b*p-1*prev).coeff (n+2)=b^(n+2)) ∧
      ((line a b*p-1*prev).coeff (n+1)=((n+2:ℕ):F)*a*b^(n+1))
    simp only [one_mul,coeff_sub,line_step,pz,h1,h2,high,next]
    push_cast
    rw [pow_succ b (n+1),pow_succ b n]
    constructor <;> ring

private theorem conic_const (a b c : F) (p : F[X]) : (conic a b c*p).coeff 0=c*p.coeff 0 := by
  simp [conic,add_mul,mul_assoc,coeff_C_mul,coeff_X_pow_mul']

private theorem conic_low (a b c : F) (p : F[X]) : (conic a b c*p).coeff 1=c*p.coeff 1+a*p.coeff 0 := by
  simp [conic,add_mul,mul_assoc,coeff_C_mul,coeff_X_pow_mul']

theorem conic_coeff (a b c : F) : ∀n : ℕ,
    (walk (conic a b c) (X^2) (n+1)).coeff 0=c^(n+1) ∧
    (walk (conic a b c) (X^2) (n+1)).coeff 1=((n+1:ℕ):F)*a*c^n
  | 0 => by simp [walk,conic,coeff_C_mul_X,coeff_C_mul_X_pow]
  | n+1 => by
    let p := walk (conic a b c) (X^2) (n+1)
    let prev := walk (conic a b c) (X^2) n
    obtain ⟨cc,lc⟩ := conic_coeff a b c n
    change p.coeff 0=c^(n+1) at cc
    change p.coeff 1=((n+1:ℕ):F)*a*c^n at lc
    change ((conic a b c*p-X^2*prev).coeff 0=c^(n+2)) ∧
      ((conic a b c*p-X^2*prev).coeff 1=((n+2:ℕ):F)*a*c^(n+1))
    simp only [coeff_sub,conic_const,conic_low,coeff_X_pow_mul',cc,lc]
    norm_num
    push_cast
    rw [pow_succ c (n+1),pow_succ c n]
    constructor <;> ring

#print axioms trace_power
#print axioms walk_degree
#print axioms line_eval
#print axioms conic_eval
#print axioms line_coeff
#print axioms conic_coeff

end Erdos132.CyclotomicTraceRecurrence
