import Init

/-!
A pointwise sieve for the exponent of 5 in Sun's four-square problem.
The two restricted coordinates are supplied separately, so the conclusions
apply to each representation, including when an integer has several.
-/

namespace SunPrimitiveExponent

private theorem norm_lift (p x y : Nat) (hp : 0 < p)
    (units : ∀ u v : Fin p, (u.val ^ 2 + v.val ^ 2) % p = 0 →
      u.val = 0 ∧ v.val = 0)
    (h : (x ^ 2 + y ^ 2) % p = 0) : (x ^ 2 + y ^ 2) % (p ^ 2) = 0 := by
  let u : Fin p := ⟨x % p, Nat.mod_lt _ hp⟩
  let v : Fin p := ⟨y % p, Nat.mod_lt _ hp⟩
  have h' : (u.val ^ 2 + v.val ^ 2) % p = 0 := by
    simpa [u, v, Nat.add_mod, ← Nat.pow_mod] using h
  obtain ⟨hx, hy⟩ := units u v h'
  obtain ⟨s, rfl⟩ := Nat.dvd_iff_mod_eq_zero.mpr (show x % p = 0 from hx)
  obtain ⟨t, rfl⟩ := Nat.dvd_iff_mod_eq_zero.mpr (show y % p = 0 from hy)
  apply Nat.dvd_iff_mod_eq_zero.mp
  exact ⟨s ^ 2 + t ^ 2, by grind⟩

private theorem seven_units : ∀ u v : Fin 7,
    (u.val ^ 2 + v.val ^ 2) % 7 = 0 → u.val = 0 ∧ v.val = 0 := by decide

private theorem thirty_one_units : ∀ u v : Fin 31,
    (u.val ^ 2 + v.val ^ 2) % 31 = 0 → u.val = 0 ∧ v.val = 0 := by decide

private theorem three_units : ∀ u v : Fin 3,
    (u.val ^ 2 + v.val ^ 2) % 3 = 0 → u.val = 0 ∧ v.val = 0 := by decide

private theorem linear_lift (m k t : Nat) (h : 15625 % m = (1+k) % m)
    (hk : k*k % m = 0) : 15625 ^ t % m = (1 + k*t) % m := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih, h, ← Nat.mul_mod]
    have e : (1+k*t)*(1+k) = (1 + k*(t+1)) + (k*k)*t := by grind
    rw [e, Nat.add_mod, Nat.mul_mod (k*k), hk]
    simp

private theorem square_mod_eight (z : Nat) :
    z ^ 2 % 8 = 0 ∨ z ^ 2 % 8 = 1 ∨ z ^ 2 % 8 = 4 := by
  have table : ∀ u : Fin 8, u.val ^ 2 % 8 = 0 ∨ u.val ^ 2 % 8 = 1 ∨
      u.val ^ 2 % 8 = 4 := by decide
  simpa [← Nat.pow_mod] using table ⟨z % 8, Nat.mod_lt _ (by decide)⟩

private theorem offset_mod_eight (a b p : Nat) (hp : p % 8 = 1) :
    4 ^ a * p ^ b % 8 = (if a = 0 then 1 else if a = 1 then 4 else 0) := by
  have hb : p ^ b % 8 = 1 := by rw [Nat.pow_mod, hp, Nat.one_pow]
  rw [Nat.mul_mod, hb, Nat.mul_one, Nat.mod_mod]
  cases a with
  | zero => decide
  | succ a =>
    cases a with
    | zero => decide
    | succ a =>
      change 4 ^ (a+2) % 8 = 0
      rw [Nat.pow_add, Nat.mul_mod]
      simp

private theorem shapes {a b c d x y n : Nat} (hn : n % 8 = 7)
    (h : n = 4^a * 9^b + 4^c * 25^d + x^2 + y^2) :
    (a=0 ∧ c=0) ∨ (a=1 ∧ c=0) ∨ (a=0 ∧ c=1) := by
  have ha := offset_mod_eight a b 9 (by decide)
  have hc := offset_mod_eight c d 25 (by decide)
  have hx := square_mod_eight x
  have hy := square_mod_eight y
  split at ha <;> split at hc <;> (try split at ha) <;> (try split at hc) <;> omega

private theorem drop_three {n r s x y b : Nat} (hn : n % 9 = 7)
    (hs : s % 9 = 1 ∨ s % 9 = 4) (eqn : n = r * 9^b + s + (x^2+y^2)) : b=0 := by
  cases b with
  | zero => rfl
  | succ b =>
    have hr : r * 9^(b+1) % 9 = 0 := by simp [Nat.pow_succ, ← Nat.mul_assoc]
    have hz : (x^2+y^2) % 3 = 0 := by rcases hs with h|h <;> omega
    have hz9 := norm_lift 3 x y (by decide) three_units hz
    rcases hs with h|h <;> omega

private theorem cancel_offset {base offset m : Nat}
    (h : (base+offset)%m = base%m) : m ∣ offset := by
  obtain ⟨i,j,hij⟩ := Nat.mod_eq_mod_iff.mp h
  have e : offset % m = 0 % m := Nat.mod_eq_mod_iff.mpr ⟨i,j,by omega⟩
  exact Nat.dvd_of_mod_eq_zero (by simpa using e)

private theorem replace_term {v w m : Nat} (r l z : Nat) (h : v%m=w%m) :
    (r+l*v+z)%m = (r+l*w+z)%m := by
  rw [Nat.add_mod (r+l*v) z, Nat.add_mod (r+l*w) z, Nat.add_mod r (l*v),
      Nat.add_mod r (l*w), Nat.mul_mod l v, Nat.mul_mod l w, h]

private theorem force_factor {p j l r v z t n : Nat} (hp : 0 < p)
    (unit : Nat.Coprime p (l*j)) (hn : n % (p*p) = (r+l) % (p*p))
    (hv : v % (p*p) = (1+(p*j)*t) % (p*p)) (eqn : n = r+l*v+z)
    (lift : p ∣ z → p*p ∣ z) : p ∣ t := by
  have e : ((r+l) + (p*((l*j)*t)+z)) % (p*p) = (r+l) % (p*p) := by
    calc
      _ = (r+l*(1+(p*j)*t)+z)%(p*p) := by congr 1; grind
      _ = (r+l*v+z)%(p*p) := replace_term r l z hv.symm
      _ = (r+l)%(p*p) := eqn ▸ hn
  have whole := cancel_offset e
  have small := Nat.dvd_trans (Nat.dvd_mul_right p p) whole
  have hz := (Nat.dvd_add_iff_right (Nat.dvd_mul_right p ((l*j)*t))).mpr small
  have big := (Nat.dvd_add_iff_left (lift hz)).mpr whole
  exact unit.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hp big)

/-- On this progression a second exponent divisible by 3 forces the exponent of
3 in the first root to vanish. The representation then requires 21 dividing
the second exponent in the all-odd restricted pair, or 93 dividing it in a
mixed pair. -/
theorem exponent_sieve {n a b c d x y : Nat} (hn : n % 72 = 7)
    (h7 : n % 49 = 2) (h31 : n % 961 = 5)
    (eqn : n = (2^a*3^b)^2 + (2^c*5^d)^2 + x^2+y^2) (hd : 3 ∣ d) :
    b=0 ∧ ((a=0 ∧ c=0 ∧ 21 ∣ d) ∨
      (((a=1 ∧ c=0) ∨ (a=0 ∧ c=1)) ∧ 93 ∣ d)) := by
  obtain ⟨t, rfl⟩ := hd
  have pow_square (p e : Nat) : (p^e)^2 = (p^2)^e := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm e 2]
  simp only [Nat.mul_pow, pow_square] at eqn
  change n = 4^a * 9^b + 4^c * 25^(3*t) + x^2+y^2 at eqn
  have n8 : n % 8 = 7 := by rw [← Nat.mod_mod_of_dvd n (by decide : 8 ∣ 72), hn]
  have sh := shapes n8 eqn
  have lift (m k : Nat) (h : 15625 % m = (1+k) % m) (hk : k*k % m = 0) :
      25^(3*t) % m = (1+k*t) % m := by
    rw [Nat.pow_mul]
    exact linear_lift m k t h hk
  have h9 := lift 9 0 (by decide) (by decide)
  have h49 := lift 49 42 (by decide) (by decide)
  have h961 := lift 961 248 (by decide) (by decide)
  simp only [Nat.zero_mul, Nat.add_zero] at h9
  have n9 : n % 9 = 7 := by rw [← Nat.mod_mod_of_dvd n (by decide : 9 ∣ 72), hn]
  have lift_norm (p : Nat) (hp : 0 < p)
      (units : ∀ u v : Fin p, (u.val^2+v.val^2)%p=0 → u.val=0 ∧ v.val=0) :
      p ∣ x^2+y^2 → p*p ∣ x^2+y^2 := by
    intro h
    rw [Nat.dvd_iff_mod_eq_zero, ← Nat.pow_two]
    exact norm_lift p x y hp units (Nat.dvd_iff_mod_eq_zero.mp h)
  rcases sh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals simp only [Nat.pow_zero, Nat.pow_one, Nat.one_mul] at eqn
  · have hb := drop_three (r:=1) n9 (Or.inl h9) (by simpa [Nat.add_assoc] using eqn)
    subst b
    have f := force_factor (j:=6) (l:=1) (r:=1) (by decide : 0<7) (by decide) (by simpa using h7) h49
      (by simpa [Nat.add_assoc] using eqn) (lift_norm 7 (by decide) seven_units)
    exact ⟨rfl, Or.inl ⟨rfl, rfl, Nat.mul_dvd_mul_left 3 f⟩⟩
  · have hb := drop_three (r:=4) n9 (Or.inl h9) (by simpa [Nat.add_assoc] using eqn)
    subst b
    have f := force_factor (j:=8) (l:=1) (r:=4) (by decide : 0<31) (by decide) (by simpa using h31) h961
      (by simpa [Nat.add_assoc] using eqn) (lift_norm 31 (by decide) thirty_one_units)
    exact ⟨rfl, Or.inr ⟨Or.inl ⟨rfl,rfl⟩, Nat.mul_dvd_mul_left 3 f⟩⟩
  · have h4 : (4*25^(3*t)) % 9 = 4 := by rw [Nat.mul_mod, h9]
    have hb := drop_three (r:=1) n9 (Or.inr h4) (by simpa [Nat.add_assoc] using eqn)
    subst b
    have f := force_factor (j:=8) (l:=4) (r:=1) (by decide : 0<31) (by decide) (by simpa using h31) h961
      (by simpa [Nat.add_assoc] using eqn) (lift_norm 31 (by decide) thirty_one_units)
    exact ⟨rfl, Or.inr ⟨Or.inr ⟨rfl,rfl⟩, Nat.mul_dvd_mul_left 3 f⟩⟩

/-- The progression has explicit primitive represented members of unbounded size.
The first restricted root is 1 and the second is 5. -/
theorem progression_witness (t : Nat) :
    let x := 595 + 3390408*t
    let n := 1^2 + 5^2 + x^2 + 3974^2
    n % 72 = 7 ∧ n % 49 = 2 ∧ n % 961 = 5 := by
  dsimp
  constructor
  · simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  constructor <;> simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]

end SunPrimitiveExponent

#print axioms SunPrimitiveExponent.exponent_sieve
#print axioms SunPrimitiveExponent.progression_witness
