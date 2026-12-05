import Mathlib.Tactic

/-! Complete homogeneous coefficients at four roots of unity, including one repeated root. -/

namespace W91.HermiteNodes

variable {K : Type*} [Field K]

/-- Coefficients of a series after multiplication by (1−aT)⁻¹. -/
def adjoin (a : K) (f : ℕ → K) : ℕ → K
  | 0 => f 0
  | n+1 => f (n+1) + a * adjoin a f n

/-- The coefficients of the product of geometric series for the listed nodes. -/
def homogeneous : List K → ℕ → K
  | [] => fun n => if n = 0 then 1 else 0
  | a::l => adjoin a (homogeneous l)

private theorem exchange (a b : K) (f : ℕ → K) (n : ℕ) :
    adjoin a (adjoin b f) n = adjoin b (adjoin a f) n ∧
    (a-b)*adjoin a (adjoin b f) n = a*adjoin a f n - b*adjoin b f n := by
  induction n with
  | zero =>
    constructor
    · rfl
    · change (a-b)*f 0 = a*f 0 - b*f 0
      ring
  | succ n ih =>
    constructor
    · change f (n+1) + b*adjoin b f n + a*adjoin a (adjoin b f) n =
        f (n+1) + a*adjoin a f n + b*adjoin b (adjoin a f) n
      rw [← ih.1]
      linear_combination ih.2
    · change (a-b)*(f (n+1) + b*adjoin b f n + a*adjoin a (adjoin b f) n) =
        a*(f (n+1) + a*adjoin a f n) - b*(f (n+1) + b*adjoin b f n)
      linear_combination a*ih.2

theorem homogeneous_perm {l j : List K} (h : l.Perm j) : homogeneous l = homogeneous j := by
  induction h with
  | nil => rfl
  | cons a _ ih => change adjoin a _ = adjoin a _; rw [ih]
  | swap a b l => funext n; exact (exchange _ _ _ n).1
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem dividedStep (a b : K) (l : List K) (n : ℕ) :
    (a-b) * homogeneous (a::b::l) n =
      homogeneous (a::l) (n+1) - homogeneous (b::l) (n+1) := by
  change (a-b)*adjoin a (adjoin b (homogeneous l)) n =
    (homogeneous l (n+1) + a*adjoin a (homogeneous l) n) -
    (homogeneous l (n+1) + b*adjoin b (homogeneous l) n)
  linear_combination (exchange a b (homogeneous l) n).2

@[simp] theorem singleton (a : K) (n : ℕ) : homogeneous [a] n = a^n := by
  induction n with
  | zero => simp [homogeneous,adjoin]
  | succ n ih =>
    change (if n+1=0 then 1 else 0) + a*homogeneous [a] n = a^(n+1)
    simp [ih,pow_succ,mul_comm]

theorem pair_self (a : K) (n : ℕ) : homogeneous [a,a] n = ((n:K)+1)*a^n := by
  induction n with
  | zero => simp [homogeneous,adjoin]
  | succ n ih =>
    change homogeneous [a] (n+1) + a*homogeneous [a,a] n = _
    rw [singleton,ih]
    push_cast
    rw [pow_succ]
    ring

private theorem pair_distinct (k : ℕ) (a b : K) (ha : a^(k+2)=1)
    (hb : b^(k+2)=1) (hab : a ≠ b) : homogeneous [a,b] (k+2) = 1 := by
  have h := dividedStep a b [] (k+2)
  have ha' : a^((k+2)+1) = a := by rw [pow_succ,ha,one_mul]
  have hb' : b^((k+2)+1) = b := by rw [pow_succ,hb,one_mul]
  rw [singleton,singleton,ha',hb'] at h
  apply mul_left_cancel₀ (sub_ne_zero.mpr hab)
  simpa only [mul_one] using h

private theorem triple_distinct (k : ℕ) (a b c : K) (ha : a^(k+2)=1)
    (hb : b^(k+2)=1) (hc : c^(k+2)=1) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    homogeneous [a,b,c] (k+1) = 0 := by
  have h := dividedStep a b [c] (k+1)
  rw [pair_distinct k a c ha hc hac, pair_distinct k b c hb hc hbc, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hab)

/-- At four distinct (k+2)-nd roots, the degree-k coefficient is zero. -/
theorem four_distinct (k : ℕ) (a b c d : K) (ha : a^(k+2)=1)
    (hb : b^(k+2)=1) (hc : c^(k+2)=1) (hd : d^(k+2)=1)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    homogeneous [a,b,c,d] k = 0 := by
  have h := dividedStep a b [c,d] k
  rw [triple_distinct k a c d ha hc hd hac had hcd,
    triple_distinct k b c d hb hc hd hbc hbd hcd,sub_self] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hab)

private theorem triple_repeat (k : ℕ) (a b : K) (hchar : (k:K)+1 = 0)
    (ha : a^(k+2)=1) (hb : b^(k+2)=1) (hab : a ≠ b) :
    homogeneous [b,a,a] (k+1) = 1/(a-b) := by
  have h := dividedStep b a [a] (k+1)
  rw [pair_distinct k b a hb ha hab.symm,pair_self,ha,mul_one] at h
  push_cast at h
  apply (eq_div_iff (sub_ne_zero.mpr hab)).mpr
  linear_combination -h + hchar

/-- A single repeated node has the reciprocal product of its two distinct differences.
For an order-q field, use k=q−1. -/
theorem four_repeat (k : ℕ) (a b c : K) (hchar : (k:K)+1 = 0)
    (ha : a^(k+2)=1) (hb : b^(k+2)=1) (hc : c^(k+2)=1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    homogeneous [b,c,a,a] k = 1/((a-b)*(a-c)) := by
  have h := dividedStep b c [a,a] k
  rw [triple_repeat k a b hchar ha hb hab,triple_repeat k a c hchar ha hc hac] at h
  field_simp [sub_ne_zero.mpr hab,sub_ne_zero.mpr hac] at h ⊢
  apply mul_left_cancel₀ (sub_ne_zero.mpr hbc)
  linear_combination h

end W91.HermiteNodes
