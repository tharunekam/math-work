prelude
import RamseyTwinForest

namespace Erdos77AdaptiveTwins

private theorem sum_comparison (n : Nat) (f g : Nat→Nat) (h : ∀i,i<n → f i≤g i) :
    sumN n f≤sumN n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

private theorem constant_sum (n b : Nat) : sumN n (fun _ => b)=n*b := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [sumN,ih,Nat.succ_mul]

private theorem spike_sum (n i a b : Nat) : sumN n (fun j => if j=i then a else b)=
    if i<n then a+(n-1)*b else n*b := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    rw [sumN,ih,Nat.succ_sub_one,Nat.succ_mul]
    by_cases old:i<n
    · have yes:i<n+1:=by omega
      have diff:n≠i:=by omega
      rw [if_pos old,if_neg diff,if_pos yes]
      have h:(n-1)*b+b=n*b:=by rw [←Nat.succ_mul,show (n-1).succ=n by omega]
      omega
    · by_cases eq:n=i
      · subst i
        simp [old,Nat.add_comm]
      · have no:¬i<n+1:=by omega
        rw [if_neg old,if_neg eq,if_neg no]

private theorem peak (n : Nat) (f : Nat→Nat) (pos:0<n) :
    ∃i,i<n ∧ ∀j,j<n → f j≤f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases z:n=0
    · subst n
      refine ⟨0,by decide,?_⟩
      intro j hj
      have e:j=0:=by omega
      exact e ▸ Nat.le_refl (f 0)
    · obtain ⟨i,hi,top⟩:=ih (by omega)
      by_cases h:f n≤f i
      · exact ⟨i,by omega,fun j hj => by by_cases e:j=n; exact e ▸ h; exact top j (by omega)⟩
      · exact ⟨n,by omega,fun j hj => by
          by_cases e:j=n
          · exact e ▸ Nat.le_refl (f n)
          · exact Nat.le_trans (top j (by omega)) (Nat.le_of_not_ge h)⟩

/-- The mixed terms in the binomial expansion are bounded below by
their values at a=b. This form handles d=0 without division. -/
theorem binomial_floor (a b d : Nat) (h:b≤a) :
    a^d+(2^d-1)*b^d≤(a+b)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    let A:=a^d
    let B:=b^d
    let z:=(2:Nat)^d-1
    have hp:(0:Nat)<2^d:=Nat.pow_pos (by decide)
    have zz:(2:Nat)^(d+1)-1=z+z+1:=by dsimp [z];rw [Nat.pow_succ];omega
    have l:B*b≤A*b:=Nat.mul_le_mul_right b (Nat.pow_le_pow_left h d)
    have k:z*(B*b)≤z*(B*a):=Nat.mul_le_mul_left z (Nat.mul_le_mul_left B h)
    have gain:A*a+(B*b)+z*(B*b)+z*(B*b)≤(A+z*B)*(a+b) := by
      rw [Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_assoc z B a,Nat.mul_assoc z B b]
      omega
    calc
      a^(d+1)+(2^(d+1)-1)*b^(d+1)=A*a+(B*b)+z*(B*b)+z*(B*b) := by
        rw [Nat.pow_succ a,Nat.pow_succ b,zz,Nat.add_mul,Nat.add_mul,Nat.one_mul]
        dsimp [A,B]
        omega
      _ ≤ (A+z*B)*(a+b) := gain
      _ ≤ (a+b)^d*(a+b) := Nat.mul_le_mul_right _ ih
      _ = (a+b)^(d+1) := (Nat.pow_succ _ _).symm

/-- If each pair of distinct weights fits within W, at most 2^d
weights have total degree-d moment at most W^d. -/
theorem bounded_width_moment (n d W : Nat) (f : Nat→Nat)
    (width:n≤2^d) (each:∀i,i<n → f i≤W)
    (pairs:∀i,i<n → ∀j,j<n → i≠j → f i+f j≤W) :
    sumN n (fun i => f i^d)≤W^d := by
  by_cases empty:n=0
  · subst n;exact Nat.zero_le _
  obtain ⟨i,hi,top⟩:=peak n f (by omega)
  let a:=f i
  by_cases small:2*a≤W
  · have bound:=sum_comparison n (fun j => f j^d) (fun _ => a^d)
      (fun j hj => Nat.pow_le_pow_left (top j hj) d)
    rw [constant_sum] at bound
    calc
      sumN n (fun j => f j^d) ≤ n*a^d := bound
      _ ≤ 2^d*a^d := Nat.mul_le_mul_right _ width
      _ = (2*a)^d := (Nat.mul_pow _ _ _).symm
      _ ≤ W^d := Nat.pow_le_pow_left small d
  · let b:=W-a
    have le:a≤W:=each i hi
    have ba:b≤a:=by dsimp [b];omega
    have ab:a+b=W:=by dsimp [b];omega
    have bound:=sum_comparison n (fun j => f j^d) (fun j => if j=i then a^d else b^d) (by
      intro j hj
      by_cases eq:j=i
      · subst j;rw [if_pos rfl];exact Nat.le_refl _
      · rw [if_neg eq]
        have comb:=pairs j hj i hi eq
        apply Nat.pow_le_pow_left _ d
        dsimp [b,a];omega)
    rw [spike_sum,if_pos hi] at bound
    have length:n-1≤2^d-1:=by omega
    calc
      sumN n (fun j => f j^d)≤a^d+(n-1)*b^d := bound
      _ ≤ a^d+(2^d-1)*b^d := Nat.add_le_add_left (Nat.mul_le_mul_right _ length) _
      _ ≤ (a+b)^d := binomial_floor a b d ba
      _ = W^d := congrArg (fun w => w^d) ab

end Erdos77AdaptiveTwins

#print axioms Erdos77AdaptiveTwins.binomial_floor
#print axioms Erdos77AdaptiveTwins.bounded_width_moment
