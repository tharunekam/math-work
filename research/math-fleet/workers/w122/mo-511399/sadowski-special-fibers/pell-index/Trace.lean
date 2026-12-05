import Init

namespace NegativePell
structure Q where
  x : Int
  y : Int
  deriving DecidableEq

def mul (d : Int) (u v : Q) : Q := ⟨u.x*v.x+d*u.y*v.y, u.x*v.y+u.y*v.x⟩
def norm (d : Int) (u : Q) := u.x^2-d*u.y^2
def P (a : Int) : Nat → Q
  | 0 => ⟨1,0⟩
  | n+1 => mul (a^2+1) (P a n) ⟨a,1⟩
abbrev T (a : Int) (n : Nat) := (P a n).x

theorem assoc (d : Int) (u v w : Q) : mul d (mul d u v) w=mul d u (mul d v w) := by
  cases u; cases v; cases w; unfold mul; congr 1 <;> grind only

theorem addP (a : Int) (m n : Nat) : P a (m+n)=mul (a^2+1) (P a m) (P a n) := by
  induction n with
  | zero => simp [P,mul]
  | succ n ih => rw [Nat.add_succ,P,ih,assoc]; rfl

theorem norm_mul (d : Int) (u v : Q) : norm d (mul d u v)=norm d u*norm d v := by
  unfold norm mul; grind only

theorem norm_rec (a : Int) (n : Nat) : norm (a^2+1) (P a (n+1))= -norm (a^2+1) (P a n) := by
  rw [P,norm_mul]; unfold norm; grind only

theorem norm_even (a : Int) (n : Nat) : norm (a^2+1) (P a (2*n))=1 := by
  induction n with
  | zero => simp [P,norm]
  | succ n ih => rw [show 2*(n+1)=2*n+1+1 by omega,norm_rec,norm_rec,ih]; decide

theorem norm_odd (a : Int) (n : Nat) : norm (a^2+1) (P a (2*n+1))= -1 := by
  rw [norm_rec,norm_even]

theorem cassini (d : Int) (u v : Q) :
    (mul d u v).x^2-u.x*(mul d (mul d u v) v).x= -(norm d u)*d*v.y^2 := by
  unfold mul norm; grind only

theorem trace_mul (d : Int) (u v : Q) :
    (mul d (mul d u v) v).x+norm d v*u.x=2*(mul d u v).x*v.x := by
  unfold mul norm; grind only

theorem trace_mul_index (a : Int) (b n : Nat) :
    T a (b+n+n) + norm (a^2+1) (P a n)*T a b =2*T a (b+n)*T a n := by
  change (P a (b+n+n)).x+_*(P a b).x=2*(P a (b+n)).x*(P a n).x
  rw [addP a (b+n) n,addP a b n]; exact trace_mul _ _ _

theorem double_trace (a : Int) (n : Nat) :
    T a (2*n)=2*(T a n)^2-norm (a^2+1) (P a n) := by
  have h:=trace_mul_index a 0 n
  simp [T,P] at h
  rw [show 2*n=n+n by omega]; unfold T; grind only

theorem middle_difference (a : Int) (i n : Nat)
    (h : norm (a^2+1) (P a i)= -1) :
    (T a (i+n))^2-(1+T a i*T a (i+n+n))=(T a n)^2-norm (a^2+1) (P a n)-1 := by
  have z := cassini (a^2+1) (P a i) (P a n)
  rw [h,←addP,←addP] at z
  unfold norm T; grind only

theorem trace_step (a : Int) (n : Nat) :
    T a (n+2)=2*a*T a (n+1)+T a n := by
  have h:=trace_mul_index a n 1
  have hn:=norm_odd a 0
  change norm (a^2+1) (P a 1)= -1 at hn
  rw [hn] at h; have h1 : T a 1=a := by simp [T,P,mul]
  rw [h1] at h; grind only

theorem pos (a : Int) (ha : 1≤a) (n : Nat) : 1≤T a n ∧ 1≤T a (n+1) := by
  induction n with
  | zero => simp [T,P,mul]; omega
  | succ n ih =>
      rw [show n.succ+1=n+2 by omega,trace_step]
      have h:=Int.mul_nonneg (show 0≤a-1 by omega) (show 0≤T a (n+1) by omega)
      constructor
      · exact ih.2
      · grind

theorem growth (a : Int) (ha : 1≤a) (k : Nat) (hk : 0<k) : 2*T a k≤T a (k+1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  have hp:=pos a ha n
  have h:=Int.mul_nonneg (show 0≤a-1 by omega) (show 0≤T a (n+1) by omega)
  rw [show n.succ+1=n+2 by omega,trace_step]; grind

theorem mono_step (a : Int) (ha : 1≤a) (k : Nat) : T a k≤T a (k+1) := by
  cases k with
  | zero => simp [T,P,mul]; omega
  | succ k => have h:=growth a ha (k+1) (by omega); have hp:=pos a ha k; omega

theorem mono (a : Int) (ha : 1≤a) {i j : Nat} (h : i≤j) : T a i≤T a j := by
  obtain ⟨u,rfl⟩:=Nat.exists_eq_add_of_le h
  induction u with
  | zero => simp
  | succ u ih => rw [Nat.add_succ]; exact Int.le_trans (ih (by omega)) (mono_step a ha (i+u))

end NegativePell
