import W51ForcedWordCensus

/-! Simultaneous witnesses for every nonwhite p-periodic forcing.
Count the surviving word/seed pairs in both orders. One seed tests all
drivers when the number of nonwhite pairs is smaller than the block.
The explicit sufficient condition 2p ≤ 2^k gives k full test periods. -/
namespace W51.ForcedUniversalWord

open W51.ForcedArithmeticLines W51.ForcedWordCensus W51.ForcedWordReduction W51.ForcedPacked

private theorem sum_zero (n : Nat) : total (fun _ => 0) n=0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,ih]

private theorem sum_add (f g : Nat → Nat) (n : Nat) :
    total (fun i => f i+g i) n=total f n+total g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih]; omega

theorem exchange (f : Nat → Nat → Nat) (w n : Nat) :
    total (fun z => total (f z) n) w=total (fun i => total (fun z => f z i) w) n := by
  induction w with
  | zero => exact (sum_zero n).symm
  | succ w ih =>
    change total (fun z => total (f z) n) w+total (f w) n=
      total (fun i => total (fun z => f z i) w+f w i) n
    rw [ih,sum_add]

theorem member_bound (f : Nat → Nat) (n j : Nat) (small : j<n) : f j≤total f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total]
    by_cases e : j=n
    · subst j; omega
    · have before := ih (by omega)
      omega

private theorem at_least (f : Nat → Nat) (n : Nat) (positive : ∀ i, i<n → 0<f i) :
    n≤total f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have old := ih (fun i small => positive i (by omega))
    have last := positive n (by omega)
    rw [total]
    omega

theorem zero_of_sparse (f : Nat → Nat) (n : Nat) (few : total f n<n) :
    ∃ i, i<n ∧ f i=0 := by
  classical
  apply Classical.byContradiction
  intro no
  have lower := at_least f n (fun i hi => Nat.pos_of_ne_zero (fun zero => no ⟨i,hi,zero⟩))
  omega

private def score (p a e m k z i : Nat) :=
  if z=0 then 0 else (keep (digit p z) (a+(2^e*m)*i) e (k*p)).toNat

def surviving_words (p a e m k i : Nat) :=
  total (fun z => score p a e m k z i) (2^p)

/-- Total number of incidences counted from the initial seed side. -/
theorem total_surviving (p a e m k : Nat) (odd : m%2=1) :
    total (surviving_words p a e m k) (2^(k*p))+2^(k*p)=(2^k+1)^p := by
  have per_word (z : Nat) : total (score p a e m k z) (2^(k*p))=
      if z=0 then 0 else survivors p z a e m k := by
    by_cases eq : z=0
    · rw [if_pos eq]
      simpa only [score,eq,if_true] using sum_zero (2^(k*p))
    · simp only [score,eq,if_false,survivors]
  have rearrange := exchange (score p a e m k) (2^p) (2^(k*p))
  simp only [per_word] at rearrange
  change total (fun i => total (fun z => score p a e m k z i) (2^p)) (2^(k*p))+_=_
  rw [←rearrange,nonwhite_census p a e m k odd]

/-- A direct finite-ratio bound for the binomial expression. -/
theorem product_bound (x n : Nat) (range : n≤x) :
    (x-n)*(x+1)^n≤x^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prior := ih (by omega)
    have piece : (x-(n+1))*(x+1)≤x*(x-n) := by
      have pred : x-n=(x-(n+1))+1 := by omega
      rw [Nat.mul_succ,pred,Nat.mul_succ,Nat.mul_comm (x-(n+1)) x]
      omega
    calc
      (x-(n+1))*(x+1)^(n+1)=((x-(n+1))*(x+1))*(x+1)^n := by
        rw [Nat.pow_succ,Nat.mul_comm ((x+1)^n) (x+1),Nat.mul_assoc]
      _ ≤ (x*(x-n))*(x+1)^n := Nat.mul_le_mul_right _ piece
      _ = x*((x-n)*(x+1)^n) := Nat.mul_assoc _ _ _
      _ ≤ x*x^(n+1) := Nat.mul_le_mul_left _ prior
      _ = x^((n+1)+1) := by rw [Nat.pow_succ x (n+1),Nat.mul_comm]

theorem binomial_lt_double (x p : Nat) (positive : 0<p) (ample : 2*p≤x) :
    (x+1)^p<2*x^p := by
  cases p with
  | zero => omega
  | succ n =>
    have prior := product_bound x n (by omega)
    have pred : x-n=(x-(n+1))+1 := by omega
    have piece : (x-(n+1))*(x+1)<x*(x-n) := by
      rw [Nat.mul_succ,pred,Nat.mul_succ,Nat.mul_comm (x-(n+1)) x]
      omega
    have less : (x-(n+1))*(x+1)^(n+1)<(x-(n+1))*(2*x^(n+1)) := by
      calc
        (x-(n+1))*(x+1)^(n+1)=((x-(n+1))*(x+1))*(x+1)^n := by
          rw [Nat.pow_succ,Nat.mul_comm ((x+1)^n) (x+1),Nat.mul_assoc]
        _ < (x*(x-n))*(x+1)^n :=
          Nat.mul_lt_mul_of_pos_right piece (Nat.pow_pos (by omega))
        _ = x*((x-n)*(x+1)^n) := Nat.mul_assoc _ _ _
        _ ≤ x*x^(n+1) := Nat.mul_le_mul_left _ prior
        _ ≤ ((x-(n+1))*2)*x^(n+1) := Nat.mul_le_mul_right _ (by omega)
        _ = (x-(n+1))*(2*x^(n+1)) := Nat.mul_assoc _ _ _
    exact Nat.lt_of_not_ge (fun ge => (Nat.not_le_of_lt less) (Nat.mul_le_mul_left _ ge))

/-- One seed in each translated block witnesses every nonzero encoded
word within the same k full periods. This conclusion uses only the
exact binomial threshold on the number of periods. -/
theorem common_exact (p a e m k : Nat) (odd : m%2=1)
    (enough : (2^k+1)^p<2*2^(k*p)) :
    ∃ i, i<2^(k*p) ∧ ∀ z, 0<z → z<2^p → ∃ t, e≤t ∧ t<e+k*p ∧
      digit p z t=true ∧ cells (digit p z) (a+(2^e*m)*i) t 0=digit p z (t+1) := by
  classical
  let N : Nat := 2^(k*p)
  have few : total (surviving_words p a e m k) N<N := by
    have count := total_surviving p a e m k odd
    dsimp only [N]
    omega
  obtain ⟨i,small,empty⟩ := zero_of_sparse _ N few
  refine ⟨i,small,?_⟩
  intro z positive fit
  have one := member_bound (fun u => score p a e m k u i) (2^p) z fit
  change score p a e m k z i≤surviving_words p a e m k i at one
  rw [empty,score,if_neg (Nat.ne_of_gt positive)] at one
  apply Classical.byContradiction
  intro no
  have same := (keep_true_iff (digit p z) (a+(2^e*m)*i) e (k*p)).mpr
    (fun t lo hi on equal => no ⟨t,lo,hi,on,equal⟩)
  rw [same] at one
  exact (by decide : ¬(true.toNat≤0)) one

/-- The tested time window of k*p ticks suffices whenever 2^k≥2p. -/
theorem common_period (p a e m k : Nat) (positive : 0<p) (odd : m%2=1)
    (enough : 2*p≤2^k) :
    ∃ i, i<2^(k*p) ∧ ∀ w : Nat → Bool, (∀ t, w (t+p)=w t) → (∃ t, w t=true) →
      ∃ t, e≤t ∧ t<e+k*p ∧ w t=true ∧ cells w (a+(2^e*m)*i) t 0=w (t+1) := by
  have limit := binomial_lt_double (2^k) p positive enough
  rw [←Nat.pow_mul] at limit
  obtain ⟨i,inside,all⟩ := common_exact p a e m k odd limit
  refine ⟨i,inside,?_⟩
  intro w period black
  obtain ⟨z,nonzero,fit,recovers⟩ := encoded_nonwhite w p positive period black
  simpa only [recovers] using all z nonzero fit

#print axioms exchange
#print axioms member_bound
#print axioms zero_of_sparse
#print axioms product_bound
#print axioms total_surviving
#print axioms binomial_lt_double
#print axioms common_exact
#print axioms common_period
end W51.ForcedUniversalWord
