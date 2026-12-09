namespace SierpinskiVaughan

def weighted (n : ℕ) : Prop := ∃ x : ℕ, n<5*x ∧ 3*x≤n ∧
  (1000000000000≤n → 108*(5*x-n)≤n) ∧ ∃ a b : ℕ, a∣x ∧ b∣x ∧ (5*x-n)∣a+b

/-- Vaughan's parameters give the first weighted branch, with 3x ≤ n and
explicit divisors s and k of x = stk. -/
theorem explicit_weight {n r s t k : ℕ} (hr : 0<r) (hs : 0<s)
    (ht : 0<t) (hk : 0<k) (identity : 5*r*s*t*k=r*n+s+k) :
    n<5*(s*t*k) ∧ 3*(s*t*k)≤n ∧ s∣s*t*k ∧ k∣s*t*k ∧
    (5*(s*t*k)-n)∣s+k := by
  let x := s*t*k
  have equ : r*(5*x)=r*n+(s+k) := by dsimp [x]; nlinarith only [identity]
  have sx : s≤x := by
    simpa only [x,Nat.mul_assoc,Nat.mul_one] using Nat.mul_le_mul_left s (Nat.mul_pos ht hk)
  have kx : k≤x := by
    simpa only [x,Nat.one_mul] using Nat.mul_le_mul_right k (Nat.mul_pos hs ht)
  have rx : x≤r*x := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right x hr
  have lower : n<5*x := by
    by_contra! bad
    have h := Nat.mul_le_mul_left r bad
    omega
  have upper : 3*x≤n := by
    apply Nat.le_of_mul_le_mul_left _ hr
    nlinarith only [equ,sx,kx,rx]
  have posS : s∣x := ⟨t*k,by dsimp [x]; ring⟩
  have posK : k∣x := ⟨s*t,by dsimp [x]; ring⟩
  refine ⟨lower,upper,posS,posK,r,?_⟩
  change s+k = (5*x-n)*r
  rw [Nat.sub_mul,Nat.mul_comm (5*x) r,Nat.mul_comm n r,equ]
  omega


/-- The exact size of the offset of the first denominator, in terms of
its certificate modulus. -/
theorem offset_formula {n q r s t k : ℕ} (hr : 0<r)
    (shape : q+1=5*r*s*t) (value : q*k=r*n+s) :
    q*(5*(s*t*k)-n)=n+5*s^2*t := by
  have identity : 5*r*s*t*k=r*n+s+k := by
    rw [←shape,Nat.add_mul,Nat.one_mul,value]
  let x := s*t*k
  have product : r*(5*x)=r*n+(s+k) := by dsimp [x]; nlinarith only [identity]
  have rd : (5*x-n)*r=s+k := by
    rw [Nat.sub_mul,Nat.mul_comm (5*x) r,Nat.mul_comm n r,product]
    omega
  change q*(5*x-n)=n+5*s^2*t
  apply Nat.eq_of_mul_eq_mul_right hr
  calc
    q*(5*x-n)*r = q*(s+k) := by rw [Nat.mul_assoc,rd]
    _ = n*r+(q+1)*s := by nlinarith only [value]
    _ = (n+5*s^2*t)*r := by rw [shape]; ring


theorem of_congruence {n r s t : ℕ} (hr : 0<r) (hs : 0<s) (ht : 0<t)
    (qsize : 108<5*r*s*t-1)
    (overhead : 108*(5*s^2*t)≤(5*r*s*t-1-108)*1000000000000)
    (hit : 5*r*s*t-1∣r*n+s) : weighted n := by
  obtain ⟨k,val⟩ := hit
  let q := 5*r*s*t-1
  have hq : 0<q := by dsimp [q]; omega
  have qp : q+1=5*r*s*t := by dsimp [q]; omega
  have vk : q*k=r*n+s := val.symm
  have hk : 0<k := by
    by_contra! z
    have iz : k=0 := by omega
    rw [iz,Nat.mul_zero] at vk
    omega
  have idn : 5*r*s*t*k=r*n+s+k := by rw [←qp,Nat.add_mul,Nat.one_mul,vk]
  obtain ⟨lo,hi,ss,kk,div⟩ := explicit_weight hr hs ht hk idn
  refine ⟨s*t*k,lo,hi,?_,s,k,ss,kk,div⟩
  intro large
  have high : 108*(5*s^2*t)≤(q-108)*n :=
    overhead.trans (Nat.mul_le_mul_left (q-108) large)
  have split : 108+(q-108)=q := by dsimp [q]; omega
  have form := offset_formula hr qp vk
  apply Nat.le_of_mul_le_mul_left _ hq
  calc
    q*(108*(5*(s*t*k)-n))=108*(q*(5*(s*t*k)-n)) := by ring
    _ = 108*(n+5*s^2*t) := by rw [form]
    _ ≤ (108+(q-108))*n := by nlinarith only [high]
    _ = q*n := by rw [split]

end SierpinskiVaughan
