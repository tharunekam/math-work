prelude
import PhaseHalving

namespace Rule30AdaptiveCensus
open Rule30WrapPhase (total)

def Law (enabled gate : Nat → Nat → Bool) : Prop :=
  ∀ r m, enabled r (m+2^r)=enabled r m ∧
    gate r (m+2^r)=(gate r m ^^ enabled r m)

def stake (enabled gate : Nat → Nat → Bool) : Nat → Nat → Nat
  | 0, _ => 1
  | r+1, m => if enabled r m then
      (if gate r m then 0 else 2*stake enabled gate r m) else stake enabled gate r m

def observations (enabled : Nat → Nat → Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | r+1, m => observations enabled r m+(if enabled r m then 1 else 0)

private theorem double_pow (r : Nat) : 2^(r+1)=2^r+2^r := by rw [Nat.pow_succ];omega

theorem periodic (enabled gate : Nat → Nat → Bool) (h : Law enabled gate) (r m : Nat) :
    stake enabled gate r (m+2^r)=stake enabled gate r m := by
  induction r generalizing m with
  | zero => rfl
  | succ r ih =>
    rw [double_pow,show m+(2^r+2^r)=(m+2^r)+2^r by omega]
    simp only [stake,(h r _).1,(h r _).2,ih]
    cases enabled r m <;> cases gate r m <;> rfl

theorem conserved_pair (enabled gate : Nat → Nat → Bool) (h : Law enabled gate) (r m : Nat) :
    stake enabled gate (r+1) m+stake enabled gate (r+1) (m+2^r)=2*stake enabled gate r m := by
  simp only [stake,(h r _).1,(h r _).2,periodic enabled gate h]
  cases enabled r m <;> cases gate r m <;> simp <;> omega

private theorem sum_split (v : Nat → Nat) (n m : Nat) :
    total v (n+m)=total v n+total (fun i => v (n+i)) m := by
  induction m with
  | zero => simp [total]
  | succ m ih => rw [Nat.add_succ,total,ih,total,Nat.add_assoc]

private theorem sum_pair (f g h : Nat→Nat) (pt : ∀t,f t+g t=2*h t) (n : Nat) :
    total f n+total g n=2*total h n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total]; have t:=pt n; omega

/-- Total stake over the dyadic period is exactly its size, including adaptively chosen observations. -/
theorem census (enabled gate : Nat → Nat → Bool) (h : Law enabled gate) (r : Nat) :
    total (stake enabled gate r) (2^r)=2^r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [double_pow, sum_split]
    have count:=sum_pair (stake enabled gate (r+1)) (fun t=>stake enabled gate (r+1) (2^r+t))
      (stake enabled gate r) (fun t=>by rw [Nat.add_comm (2^r) t]; exact conserved_pair enabled gate h r t) (2^r)
    omega

/-- A passing phase contributes one factor of two for each active test. -/
theorem value_of_passes (enabled gate : Nat → Nat → Bool) (r m : Nat)
    (pass : ∀j,j<r→enabled j m=true→gate j m=false) :
    stake enabled gate r m=2^observations enabled r m := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have prev:=ih (fun j hj=>pass j (by omega))
    cases e:enabled r m
    · simp [stake,observations,e,prev]
    · rw [stake,if_pos e,if_neg (by rw [pass r (by omega) e];decide),prev]
      simp only [observations,e,ite_true,Nat.pow_succ,Nat.mul_comm]

def high (enabled gate : Nat → Nat → Bool) (r k m : Nat) : Nat :=
  if 2^k≤stake enabled gate r m then 1 else 0

private theorem dominated (f g : Nat→Nat) (c : Nat) (pt : ∀t,c*f t≤g t) (n : Nat) :
    c*total f n≤total g n := by
  induction n with
  | zero => simp [total]
  | succ n ih=>simp only [total,Nat.mul_add];exact Nat.add_le_add ih (pt n)

/-- Fewer than or equal to one phase in 2^k can pass k effective independent observations. -/
theorem tail_bound (enabled gate : Nat → Nat → Bool) (h : Law enabled gate) (r k : Nat) :
    2^k*total (high enabled gate r k) (2^r)≤2^r := by
  conv => rhs; rw [←census enabled gate h r]
  apply dominated
  intro t
  unfold high
  split <;> simp_all

end Rule30AdaptiveCensus
#print axioms Rule30AdaptiveCensus.periodic
#print axioms Rule30AdaptiveCensus.census
#print axioms Rule30AdaptiveCensus.value_of_passes
#print axioms Rule30AdaptiveCensus.tail_bound
