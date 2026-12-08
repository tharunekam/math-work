import VaughanPrimeClass
import VaughanSquareDivisors

/-! Affine divisor certificates on congruence classes. Both weights have the
same first denominator on every covered class of the wheel of period 1260. -/

namespace SierpinskiPrimeWheel

open SierpinskiNormalForms SierpinskiSquareDivisors

structure Cert where
  f : ℕ
  g : ℕ
  a : ℕ
  growA : Bool
  b : ℕ
  growB : Bool
deriving DecidableEq

def part (u : ℕ) (grow : Bool) (h : ℕ) : ℕ := if grow then u*h else u
def weight (second : Bool) (n : ℕ) : ℕ := if second then n else 1

def valid (P r : ℕ) (second : Bool) (c : Cert) : Prop :=
  0<c.f ∧ c.f≤2*r ∧ 0<c.g ∧
  r+c.f=5*c.g*((r+c.f)/(5*c.g)) ∧ P=5*c.g*(P/(5*c.g)) ∧
  c.f∣P/(5*c.g) ∧ c.a∣c.g ∧ c.b∣c.g ∧
  c.f∣part c.a c.growA ((r+c.f)/(5*c.g))+
    weight second r*part c.b c.growB ((r+c.f)/(5*c.g))

instance (P r : ℕ) (s : Bool) (c : Cert) : Decidable (valid P r s c) := by
  unfold valid
  infer_instance

private theorem part_div {u g : ℕ} (d : u∣g) (flag : Bool) (h : ℕ) :
    part u flag h∣g*h := by
  cases flag
  · exact d.trans (dvd_mul_right g h)
  · exact Nat.mul_dvd_mul_right h d

private theorem linear_mod {m v : ℕ} (d : m∣v) (u k : ℕ) :
    ((u+v*k:ℕ):ZMod m)=(u:ZMod m) := by
  have z := (ZMod.natCast_eq_zero_iff v m).mpr d
  simp only [Nat.cast_add,Nat.cast_mul,z,zero_mul,add_zero]

private theorem part_mod {m h h' : ℕ} (e : (h:ZMod m)=h') (u : ℕ) (flag : Bool) :
    ((part u flag h:ℕ):ZMod m)=((part u flag h':ℕ):ZMod m) := by
  cases flag <;> simp [part,e]

theorem certificate_sound {P r n : ℕ} {s : Bool} {c : Cert}
    (ok : valid P r s c) (k : ℕ) (en : n=r+P*k) :
    ∃ x : ℕ, n<5*x ∧ 5*x≤3*n ∧ 5*x-n=c.f ∧ atDenominator x c.f (weight s n) := by
  obtain ⟨fp,cap,_,rh,ph,div,ad,bd,fit⟩ := ok
  let h₀ := (r+c.f)/(5*c.g)
  let v := P/(5*c.g)
  let h := h₀+v*k
  let x := c.g*h
  have xf : n+c.f=5*x := by
    change n+c.f=5*(c.g*(h₀+v*k))
    calc
      n+c.f=(r+c.f)+P*k := by rw [en]; ring
      _ = (5*c.g*h₀)+(5*c.g*v)*k := congrArg₂ (·+·) rh (congrArg (·*k) ph)
      _ = _ := by ring
  have rn : r≤n := by rw [en]; omega
  refine ⟨x,by omega,by omega,by omega,part c.a c.growA h,part c.b c.growB h,
    part_div ad _ _,part_div bd _ _,?_⟩
  have pf : c.f∣P := div.trans ⟨5*c.g,by change P=v*(5*c.g); calc
    P=5*c.g*v := ph
    _ = v*(5*c.g) := by ring⟩
  have hm : (h:ZMod c.f)=(h₀:ZMod c.f) := linear_mod div h₀ k
  have nm : (n:ZMod c.f)=(r:ZMod c.f) := by rw [en]; exact linear_mod pf r k
  have wm : ((weight s n:ℕ):ZMod c.f)=((weight s r:ℕ):ZMod c.f) := by
    cases s <;> simp [weight,nm]
  have fm := (ZMod.natCast_eq_zero_iff _ c.f).mpr fit
  apply (ZMod.natCast_eq_zero_iff _ c.f).mp
  simpa only [Nat.cast_add,Nat.cast_mul,wm,part_mod hm c.a c.growA,
    part_mod hm c.b c.growB] using fm

def rows : List (ℕ × Cert × Cert) := [
  (11, ⟨4,3,1,false,3,false⟩, ⟨4,3,1,false,1,false⟩),
  (31, ⟨4,7,1,false,7,false⟩, ⟨4,7,1,false,1,false⟩),
  (41, ⟨4,9,1,false,3,false⟩, ⟨4,9,1,false,3,false⟩),
  (61, ⟨9,14,2,false,7,false⟩, ⟨9,14,1,false,14,false⟩),
  (71, ⟨4,3,1,false,3,false⟩, ⟨4,3,1,false,1,false⟩),
  (101, ⟨4,21,1,false,3,false⟩, ⟨4,21,1,false,3,false⟩),
  (121, ⟨9,2,1,false,2,true⟩, ⟨9,2,1,false,2,false⟩),
  (131, ⟨4,9,1,false,1,true⟩, ⟨4,9,1,false,1,false⟩),
  (151, ⟨4,1,1,false,1,true⟩, ⟨4,1,1,false,1,false⟩),
  (181, ⟨14,3,1,false,1,true⟩, ⟨14,3,1,false,1,false⟩),
  (191, ⟨4,3,1,false,3,false⟩, ⟨4,3,1,false,1,false⟩),
  (211, ⟨4,1,1,false,1,true⟩, ⟨4,1,1,false,1,false⟩),
  (221, ⟨4,9,1,false,3,false⟩, ⟨4,9,1,false,3,false⟩),
  (241, ⟨4,7,1,false,1,true⟩, ⟨4,7,1,false,1,true⟩),
  (251, ⟨4,3,1,false,3,false⟩, ⟨4,3,1,false,1,false⟩),
  (271, ⟨4,1,1,false,1,true⟩, ⟨4,1,1,false,1,false⟩),
  (281, ⟨4,3,1,false,1,true⟩, ⟨4,3,1,false,1,true⟩),
  (311, ⟨4,63,1,false,3,false⟩, ⟨4,63,1,false,1,false⟩),
  (331, ⟨4,1,1,false,1,true⟩, ⟨4,1,1,false,1,false⟩),
  (341, ⟨4,3,1,false,1,true⟩, ⟨4,3,1,false,1,true⟩),
  (361, ⟨14,3,1,true,3,false⟩, ⟨14,3,1,false,3,true⟩),
  (391, ⟨4,1,1,false,1,true⟩, ⟨4,1,1,false,1,false⟩),
  (401, ⟨4,9,1,false,3,false⟩, ⟨4,9,1,false,3,false⟩),
  (421, ⟨9,2,1,true,2,false⟩, ⟨9,2,1,false,2,true⟩),
  (431, ⟨4,3,1,false,3,false⟩, ⟨4,3,1,false,1,false⟩),
  (451, ⟨4,7,1,false,7,false⟩, ⟨4,7,1,false,1,false⟩),
  (461, ⟨4,3,1,false,1,true⟩, ⟨4,3,1,false,1,true⟩),
  (481, ⟨9,14,1,false,14,true⟩, ⟨9,14,1,false,2,false⟩),
  (491, ⟨4,9,1,false,1,true⟩, ⟨4,9,1,false,1,false⟩),
  (521, ⟨4,21,1,false,3,false⟩, ⟨4,21,1,false,3,false⟩),
  (541, ⟨14,3,1,false,3,true⟩, ⟨14,3,1,false,3,false⟩),
  (551, ⟨4,3,1,false,3,false⟩, ⟨4,3,1,false,1,false⟩),
  (571, ⟨4,1,1,false,1,true⟩, ⟨4,1,1,false,1,false⟩),
  (601, ⟨9,2,1,true,2,false⟩, ⟨9,2,1,false,2,true⟩),
  (611, ⟨4,3,1,false,3,false⟩, ⟨4,3,1,false,1,false⟩),
  (631, ⟨4,1,1,false,1,true⟩, ⟨4,1,1,false,1,false⟩),
  (641, ⟨4,3,1,false,1,true⟩, ⟨4,3,1,false,1,true⟩),
  (661, ⟨4,7,1,false,1,true⟩, ⟨4,7,1,false,1,true⟩),
  (671, ⟨4,9,1,false,1,true⟩, ⟨4,9,1,false,1,false⟩),
  (691, ⟨4,1,1,false,1,true⟩, ⟨4,1,1,false,1,false⟩),
  (701, ⟨4,3,1,false,1,true⟩, ⟨4,3,1,false,1,true⟩),
  (731, ⟨4,21,1,false,1,true⟩, ⟨4,21,1,false,1,false⟩),
  (751, ⟨4,1,1,false,1,true⟩, ⟨4,1,1,false,1,false⟩),
  (761, ⟨4,9,1,false,3,false⟩, ⟨4,9,1,false,3,false⟩),
  (781, ⟨9,2,1,true,2,false⟩, ⟨9,2,1,false,2,true⟩),
  (811, ⟨4,1,1,false,1,true⟩, ⟨4,1,1,false,1,false⟩),
  (821, ⟨4,3,1,false,1,true⟩, ⟨4,3,1,false,1,true⟩),
  (841, ⟨9,2,1,false,2,true⟩, ⟨9,2,1,false,2,false⟩),
  (851, ⟨4,9,1,false,1,true⟩, ⟨4,9,1,false,1,false⟩),
  (871, ⟨4,7,1,false,7,false⟩, ⟨4,7,1,false,1,false⟩),
  (881, ⟨4,3,1,false,1,true⟩, ⟨4,3,1,false,1,true⟩),
  (901, ⟨9,14,1,false,2,true⟩, ⟨9,14,1,false,2,true⟩),
  (911, ⟨4,3,1,false,3,false⟩, ⟨4,3,1,false,1,false⟩),
  (941, ⟨4,63,1,false,1,true⟩, ⟨4,63,1,false,1,true⟩),
  (961, ⟨9,2,1,true,2,false⟩, ⟨9,2,1,false,2,true⟩),
  (971, ⟨4,3,1,false,3,false⟩, ⟨4,3,1,false,1,false⟩),
  (991, ⟨4,1,1,false,1,true⟩, ⟨4,1,1,false,1,false⟩),
  (1021, ⟨9,2,1,false,2,true⟩, ⟨9,2,1,false,2,false⟩),
  (1031, ⟨4,9,1,false,1,true⟩, ⟨4,9,1,false,1,false⟩),
  (1051, ⟨4,1,1,false,1,true⟩, ⟨4,1,1,false,1,false⟩),
  (1061, ⟨4,3,1,false,1,true⟩, ⟨4,3,1,false,1,true⟩),
  (1081, ⟨4,7,1,false,1,true⟩, ⟨4,7,1,false,1,true⟩),
  (1091, ⟨4,3,1,false,3,false⟩, ⟨4,3,1,false,1,false⟩),
  (1111, ⟨4,1,1,false,1,true⟩, ⟨4,1,1,false,1,false⟩),
  (1121, ⟨4,9,1,false,3,false⟩, ⟨4,9,1,false,3,false⟩),
  (1151, ⟨4,21,1,false,1,true⟩, ⟨4,21,1,false,1,false⟩),
  (1171, ⟨4,1,1,false,1,true⟩, ⟨4,1,1,false,1,false⟩),
  (1181, ⟨4,3,1,false,1,true⟩, ⟨4,3,1,false,1,true⟩),
  (1201, ⟨9,2,1,false,2,true⟩, ⟨9,2,1,false,2,false⟩),
  (1231, ⟨4,1,1,false,1,true⟩, ⟨4,1,1,false,1,false⟩),
  (1241, ⟨4,3,1,false,1,true⟩, ⟨4,3,1,false,1,true⟩)
]

def lookup (r : ℕ) : Option (Cert × Cert) := (rows.find? (fun row => row.1==r)).map Prod.snd

def checked (r : ℕ) : Bool :=
  match lookup r with
  | none => false
  | some (a,b) => decide (valid 1260 r false a ∧ valid 1260 r true b ∧ a.f=b.f ∧ a.f≤14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem classes : ∀ i : Fin 1260, i.val%5=1 → i.val%2≠0 → i.val%3≠0 →
    i.val%7≠0 → i.val≠1 → checked i.val=true := by decide

theorem both_at_small_offset {n : ℕ} (a : n%5=1) (b : n%2≠0) (c : n%3≠0) (d : n%7≠0)
    (e : n%1260≠1) :
    ∃ x : ℕ, n<5*x ∧ 5*x≤3*n ∧ 5*x-n≤14 ∧
      atDenominator x (5*x-n) 1 ∧ atDenominator x (5*x-n) n := by
  let r := n%1260
  let i : Fin 1260 := ⟨r,Nat.mod_lt _ (by decide)⟩
  have t := classes i
    (by simpa only [i,r,Nat.mod_mod_of_dvd n (by decide : 5∣1260)] using a)
    (by simpa only [i,r,Nat.mod_mod_of_dvd n (by decide : 2∣1260)] using b)
    (by simpa only [i,r,Nat.mod_mod_of_dvd n (by decide : 3∣1260)] using c)
    (by simpa only [i,r,Nat.mod_mod_of_dvd n (by decide : 7∣1260)] using d) e
  change checked r=true at t
  cases eqn : lookup r with
  | none => simp [checked,eqn] at t
  | some pair =>
    rcases pair with ⟨A,B⟩
    have h : valid 1260 r false A ∧ valid 1260 r true B ∧ A.f=B.f ∧ A.f≤14 := by
      simpa only [checked,eqn,decide_eq_true_eq] using t
    have en : n=r+1260*(n/1260) := (Nat.mod_add_div n 1260).symm
    obtain ⟨x,lo,hi,xf,one⟩ := certificate_sound h.1 (n/1260) en
    obtain ⟨y,_,_,yf,two⟩ := certificate_sound h.2.1 (n/1260) en
    have fees := h.2.2.1
    have capped := h.2.2.2
    have same : x=y := by omega
    subst y
    refine ⟨x,lo,hi,by omega,?_,?_⟩
    · simpa [xf,weight] using one
    · simpa [xf,h.2.2.1,weight] using two

private theorem prime_nonzero_mod {p q : ℕ} (hp : p.Prime) (q1 : 1<q) (ne : p≠q) :
    p%q≠0 := by
  intro h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with e|e <;> omega

theorem both_of_wheel_prime {p : ℕ} (hp : p.Prime) (p2 : p≠2) (p5 : p≠5)
    (outside : p%1260≠1) : branch p 1 ∧ branch p p := by
  by_cases e : p%5=1
  · obtain ⟨x,lo,hi,_,one,two⟩ := both_at_small_offset e
      (prime_nonzero_mod hp (by decide) p2)
      (prime_nonzero_mod hp (by decide) (by omega))
      (prime_nonzero_mod hp (by decide) (by omega)) outside
    obtain ⟨a,b,ad,bd,h⟩ := one
    obtain ⟨u,v,ud,vd,h'⟩ := two
    exact ⟨⟨x,a,b,lo,hi,ad,bd,h⟩,⟨x,u,v,lo,hi,ud,vd,h'⟩⟩
  · exact both_of_prime_residue hp p2 p5 e

private theorem prime_class_restrict (Q : ℕ → Prop)
    (easy : ∀ p : ℕ, p.Prime → p≠2 → p≠5 → p%1260≠1 → Q p) :
    (∀ p : ℕ, p.Prime → p%5=1 → Q p) ↔ (∀ p : ℕ, p.Prime → p%1260=1 → Q p) := by
  constructor
  · intro h p hp r
    apply h p hp
    have eqn : p%1260%5=p%5 := Nat.mod_mod_of_dvd p (by decide : 5∣1260)
    omega
  · intro h p hp r
    by_cases already : p%1260=1
    · exact h p hp already
    · exact easy p hp (by omega) (by omega) already

theorem first_iff_wheel_primes :
    (∀ n : ℕ, 0<n → (branch n 1 ↔ ¬firstExceptions n)) ↔
    (∀ p : ℕ, p.Prime → p%1260=1 → branch p 1) :=
  global_first_iff_prime_class.trans (prime_class_restrict _ (fun _ hp h2 h5 e =>
    (both_of_wheel_prime hp h2 h5 e).1))

theorem second_iff_wheel_primes :
    (∀ n : ℕ, 0<n → (branch n n ↔ ¬∃ e : ℕ, n=5^e)) ↔
    (∀ p : ℕ, p.Prime → p%1260=1 → branch p p) :=
  global_second_iff_prime_class.trans (prime_class_restrict _ (fun _ hp h2 h5 e =>
    (both_of_wheel_prime hp h2 h5 e).2))

theorem either_iff_wheel_primes :
    (∀ n : ℕ, 0<n → (SierpinskiVaughan.weighted n ↔ n≠1 ∧ n≠5)) ↔
    (∀ p : ℕ, p.Prime → p%1260=1 → SierpinskiVaughan.weighted p) :=
  global_either_iff_prime_class.trans (prime_class_restrict _ (fun _ hp h2 h5 e =>
    weighted_iff_branches.mpr (Or.inl (both_of_wheel_prime hp h2 h5 e).1)))

end SierpinskiPrimeWheel
