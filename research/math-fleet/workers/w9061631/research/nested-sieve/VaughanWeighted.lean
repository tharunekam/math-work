import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-! Vaughan's soluble residue classes give the precise weighted-divisor
certificate requested in the registered Sierpiński R2 parent. -/

namespace SierpinskiVaughan

/-- The conclusion of the registered R2 second hypothesis. -/
def weighted (n : ℕ) : Prop := ∃ x : ℕ, n<5*x ∧ 5*x≤3*n ∧ ∃ a b : ℕ,
  a∣x ∧ b∣x ∧ ((5*x-n)∣a+b ∨ (5*x-n)∣a+n*b)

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

/-- Direct transfer of Vaughan's 1970 congruence to the canonical target. -/
theorem of_congruence {n r s t : ℕ} (hr : 0<r) (hs : 0<s) (ht : 0<t)
    (hit : 5*r*s*t-1 ∣ r*n+s) : weighted n := by
  obtain ⟨k,eqn⟩ := hit
  have positive : 0<5*r*s*t := by positivity
  have hk : 0<k := by
    by_contra! iz
    have z : k=0 := by omega
    simp only [z,Nat.mul_zero] at eqn
    omega
  have rec : 5*r*s*t=(5*r*s*t-1)+1 := by omega
  have identity : 5*r*s*t*k=r*n+s+k := by
    calc
      5*r*s*t*k = ((5*r*s*t-1)+1)*k := congrArg (fun x : ℕ => x*k) rec
      _ = (5*r*s*t-1)*k+k := by ring
      _ = _ := by rw [←eqn]
  obtain ⟨hl,hu,sd,kd,last⟩ := explicit_weight hr hs ht hk identity
  exact ⟨s*t*k,hl,by omega,s,k,sd,kd,Or.inl last⟩

private theorem zero_iff {q n r s : ℕ} :
    q∣r*n+s ↔ (r:ZMod q)*n+s=0 := by
  simpa only [Nat.cast_add,Nat.cast_mul] using (ZMod.natCast_eq_zero_iff (r*n+s) q).symm

/-- A single n cannot satisfy two different reduced slopes with small
cross-products modulo the same q. This argument also works for composite q. -/
theorem unique_small_slope {n q r s u v : ℕ}
    (hr : 0<r) (hrs : r.Coprime s) (huv : u.Coprime v)
    (ha : s*u<q) (hb : v*r<q)
    (h₁ : q∣r*n+s) (h₂ : q∣u*n+v) : r=u ∧ s=v := by
  have z₁ := zero_iff.mp h₁
  have z₂ := zero_iff.mp h₂
  have eqmod : ((s*u:ℕ):ZMod q)=((v*r:ℕ):ZMod q) := by
    push_cast
    linear_combination (u:ZMod q)*z₁-(r:ZMod q)*z₂
  have eqn : s*u=v*r := by simpa only [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using
    (ZMod.natCast_eq_natCast_iff' (s*u) (v*r) q).mp eqmod
  have dr : r∣u := hrs.dvd_of_dvd_mul_left (by rw [eqn]; exact dvd_mul_left _ _)
  have du : u∣r := huv.dvd_of_dvd_mul_left (by rw [←eqn]; exact dvd_mul_left _ _)
  have same : r=u := Nat.dvd_antisymm dr du
  subst u
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_right hr eqn⟩

/-- Every displayed reduced slope at a prime has a residue representative. -/
theorem slope_exists {q r s : ℕ} [Fact q.Prime] (hr : 0<r) (small : r<q) :
    ∃ a : ℕ, a<q ∧ q∣r*a+s := by
  let z : ZMod q := -(s:ZMod q)/(r:ZMod q)
  have nz : (r:ZMod q)≠0 := by
    intro eqn
    exact (not_lt_of_ge (Nat.le_of_dvd hr ((ZMod.natCast_eq_zero_iff r q).mp eqn))) small
  refine ⟨z.val,z.val_lt,zero_iff.mpr ?_⟩
  rw [ZMod.natCast_zmod_val]
  dsimp [z]
  field_simp [nz] <;> ring

theorem prime_slope_certifies {n q r s : ℕ} (hr : 0<r) (hs : 0<s)
    (modulus : 5*r*s∣q+1) (fit : q∣r*n+s) : weighted n := by
  obtain ⟨t,ht⟩ := modulus
  have tp : 0<t := by
    by_contra! hn
    have z : t=0 := by omega
    simp [z] at ht
  apply of_congruence hr hs tp
  have eqn : 5*r*s*t-1=q := by omega
  simpa only [eqn] using fit

/-- The exact size of the offset of the first denominator, in terms of
its certificate modulus. -/
theorem offset_formula {n q r s t k : ℕ} (hr : 0<r) (hs : 0<s) (ht : 0<t)
    (hk : 0<k) (shape : q+1=5*r*s*t) (value : q*k=r*n+s) :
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

/-- If n exceeds the coefficient overhead then the relative offset is
at most 2/q. This holds for all composite as well as prime n. -/
theorem offset_bound {n q r s t k S : ℕ} (hr : 0<r) (hs : 0<s) (ht : 0<t)
    (hk : 0<k) (shape : q+1=5*r*s*t) (value : q*k=r*n+s)
    (small : s≤S) (large : (q+1)*S≤n) : q*(5*(s*t*k)-n)≤2*n := by
  rw [offset_formula hr hs ht hk shape value]
  have sr : s≤r*S := small.trans (by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right S hr)
  have h := Nat.mul_le_mul_left (5*s*t) sr
  rw [shape] at large
  nlinarith only [h,large]

end SierpinskiVaughan
