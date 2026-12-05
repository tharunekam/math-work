module
prelude
public import ExtremalCounts

@[expose] public section
namespace Erdos41.RationalPowerEndpoints
open ExtremalCounts

def weight (p q d e : Nat) : Nat := p^e*q^(d-e)

private theorem count_mod (xs : List Nat) (f : Nat → Nat) (m x c : Nat)
    (value_mod : ∀ e∈xs, f e%m=(if e=x then c%m else 0)) :
    (xs.map f).sum%m=(xs.count x*c)%m := by
  induction xs with
  | nil => simp
  | cons e xs ih =>
    have here := value_mod e (by simp)
    have tail := ih (fun y hy => value_mod y (List.mem_cons_of_mem e hy))
    by_cases h : e=x
    · subst e
      simp only [List.map_cons,List.sum_cons,List.count_cons_self,Nat.succ_mul]
      rw [Nat.add_comm (f x),Nat.add_mod,tail,Nat.add_mod (xs.count x*c)]
      simp only [if_true] at here
      rw [here]
    · simp only [List.map_cons,List.sum_cons,List.count_cons_of_ne h]
      rw [Nat.add_mod,tail]
      rw [if_neg h] at here
      rw [here,Nat.zero_add,Nat.mod_mod]

private theorem endpoint_count (xs ys : List Nat) (f : Nat → Nat) (m x c : Nat)
    (gcd : Nat.gcd m c=1) (present : x∈xs) (absent : x∉ys)
    (first : ∀ e∈xs, f e%m=(if e=x then c%m else 0))
    (second : ∀ e∈ys, f e%m=(if e=x then c%m else 0))
    (same : (xs.map f).sum=(ys.map f).sum) : m≤xs.count x := by
  have eq := congrArg (fun v : Nat => v%m) same
  rw [count_mod xs f m x c first, count_mod ys f m x c second,
    List.count_eq_zero.mpr absent,Nat.zero_mul,Nat.zero_mod] at eq
  have divides := Nat.dvd_mul_gcd_iff_dvd_mul.mpr (Nat.dvd_of_mod_eq_zero eq)
  rw [gcd,Nat.mul_one] at divides
  exact Nat.le_of_dvd (List.count_pos_iff.mpr present) divides

theorem min_count (p q d : Nat) (xs ys : List Nat) (coprime : Nat.gcd p q=1)
    (present : 0∈xs) (absent : 0∉ys)
    (same : (xs.map (weight p q d)).sum=(ys.map (weight p q d)).sum) :
    p≤xs.count 0 := by
  have mod (e : Nat) : weight p q d e%p=(if e=0 then q^d%p else 0) := by
    cases e with
    | zero => simp [weight]
    | succ e =>
      have mul : weight p q d (e+1)=(p^e*q^(d-(e+1)))*p := by
        simp only [weight,Nat.pow_succ]; ac_rfl
      rw [mul,Nat.mul_mod_left]
      simp
  exact endpoint_count xs ys _ p 0 (q^d) (Nat.gcd_pow_right_of_gcd_eq_one coprime)
    present absent (fun e _ => mod e) (fun e _ => mod e) same

theorem max_count (p q d : Nat) (xs ys : List Nat) (coprime : Nat.gcd p q=1)
    (present : d∈xs) (absent : d∉ys) (bounded : ∀ e∈xs++ys, e≤d)
    (same : (xs.map (weight p q d)).sum=(ys.map (weight p q d)).sum) :
    q≤xs.count d := by
  have mod (e : Nat) (high : e≤d) :
      weight p q d e%q=(if e=d then p^d%q else 0) := by
    by_cases h : e=d
    · subst e; simp [weight]
    · have step : d-e=(d-e-1)+1 := by omega
      have mul : weight p q d e=(p^e*q^(d-e-1))*q := by
        unfold weight; conv => lhs; rw [step,Nat.pow_succ,←Nat.mul_assoc]
      rw [mul,Nat.mul_mod_left,if_neg h]
  have gcd : Nat.gcd q p=1 := (Nat.gcd_comm ..).trans coprime
  exact endpoint_count xs ys _ q d (p^d) (Nat.gcd_pow_right_of_gcd_eq_one gcd)
    present absent (fun e he => mod e (bounded e (List.mem_append_left _ he)))
    (fun e he => mod e (bounded e (List.mem_append_right _ he))) same

theorem increases (p q d a b : Nat) (hq : 0<q) (hp : q<p) (ab : a<b) (bd : b≤d) :
    weight p q d a<weight p q d b := by
  have step (e : Nat) (ed : e<d) : weight p q d e<weight p q d (e+1) := by
    have diff : d-e=d-(e+1)+1 := by omega
    have scale : q*weight p q d (e+1)=p*weight p q d e := by
      unfold weight; rw [diff,Nat.pow_succ,Nat.pow_succ]; ac_rfl
    have pos : 0<weight p q d e := Nat.mul_pos (Nat.pow_pos (Nat.lt_trans hq hp)) (Nat.pow_pos hq)
    have lt := Nat.mul_lt_mul_of_pos_right hp pos
    rw [←scale] at lt
    exact Nat.lt_of_mul_lt_mul_left lt
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases h : a=b
    · subst a; exact step b (by omega)
    · exact Nat.lt_trans (ih (by omega) (by omega)) (step b (by omega))

end Erdos41.RationalPowerEndpoints
#print axioms Erdos41.RationalPowerEndpoints.min_count
#print axioms Erdos41.RationalPowerEndpoints.max_count
#print axioms Erdos41.RationalPowerEndpoints.increases
