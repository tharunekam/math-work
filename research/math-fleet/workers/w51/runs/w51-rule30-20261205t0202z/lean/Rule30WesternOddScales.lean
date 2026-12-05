import Rule30WesternSeparation

/-!
# Odd factors of western observer spacing

At a fixed western site, replacing the distance to a second observer by an
odd multiple preserves every matching first-arrival prefix. Unlike the
eastern result, the finite western word may pass through a transient.
If it ever returns after q steps, it is already on a cycle, where the
eventual dyadic clock can be transported back to the original observer.
-/

namespace W51.WesternOddScales

open W51.WesternSeparation W51.FrozenCorrection

private def word (d R n : ℕ) (r : Fin (R+1)) : Bool := trace (d+n) r.val

private theorem clock_iff (d p R : ℕ) :
    Prefix d (d+p) R ↔ Function.Periodic (word d R) p := by
  constructor
  · intro h n
    funext r
    have eq := farther h n r.val (by omega)
    change trace (d+(n+p)) r.val = trace (d+n) r.val
    simpa only [show (d+p)+n=d+(n+p) by omega] using eq.symm
  · intro h r hr
    simpa only [word,Nat.zero_add,Nat.add_zero] using
      (congrFun (h 0) (⟨r,by omega⟩ : Fin (R+1))).symm

private theorem multiple {α : Type*} {f : ℕ → α} {p : ℕ}
    (h : Function.Periodic f p) (k : ℕ) : Function.Periodic f (k*p) := by
  induction k with
  | zero => intro n; simp
  | succ k ih =>
    intro n
    rw [Nat.succ_mul, ← Nat.add_assoc, h _, ih _]

private theorem eventual_dyadic (R : ℕ) : ∃ d, Prefix d (d+2^R) R := by
  apply (matching_iff_return (2^R) R).mpr
  refine ⟨2^R, ?_⟩
  intro j hj
  have depth : 2^j ≤ 2^R := Nat.pow_le_pow_right (by decide) hj
  have repeat_clock (k : ℕ) : west j (2^R+k*2^j) = west j (2^R) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have ready : 2^j-1 ≤ 2^R+k*2^j :=
        (Nat.sub_le _ _).trans (depth.trans (Nat.le_add_right _ _))
      rw [Nat.succ_mul, ← Nat.add_assoc, west_clock j (2^R+k*2^j) ready, ih]
  have factor : 2^R = 2^(R-j)*2^j := by rw [← pow_add, Nat.sub_add_cancel hj]
  calc
    west j (2^R) = west j (2^R+2^(R-j)*2^j) := (repeat_clock (2^(R-j))).symm
    _ = west j (2^R+2^R) := by rw [← factor]

private theorem recover {α : Type*} {f : ℕ → α} {q P : ℕ} (positive : 0<q)
    (cycle : Function.Periodic f q) (T : ℕ) (tail : ∀ n ≥ T, f (n+P)=f n) :
    Function.Periodic f P := by
  intro n
  have enough : T ≤ T*q := Nat.le_mul_of_pos_right T positive
  calc
    f (n+P) = f ((n+P)+T*q) := (multiple cycle T (n+P)).symm
    _ = f (n+T*q) := by
      rw [show n+P+T*q=n+T*q+P by omega]
      exact tail _ (by omega)
    _ = f n := multiple cycle T n

private theorem cancel {α : Type*} {f : ℕ → α} (a k p : ℕ)
    (oddPeriod : Function.Periodic f (p*(2*a+1)))
    (powerPeriod : Function.Periodic f (2^k*p)) : Function.Periodic f p := by
  induction k generalizing p with
  | zero => simpa using powerPeriod
  | succ k ih =>
    have doubled : Function.Periodic f (2*p) := by
      apply ih (2*p)
      · rw [show 2*p*(2*a+1)=2*(p*(2*a+1)) by ring]
        exact multiple oddPeriod 2
      · rw [show 2^k*(2*p)=2^(k+1)*p by rw [pow_succ]; ring]
        exact powerPeriod
    intro n
    calc
      f (n+p) = f ((n+p)+a*(2*p)) := (multiple doubled a (n+p)).symm
      _ = f n := by rw [show n+p+a*(2*p)=n+p*(2*a+1) by ring]; exact oddPeriod n

/-- At every western starting location, every finite first-arrival prefix
agrees for spacing p exactly when it agrees at any odd multiple of p. -/
theorem window_odd_factor (d p a R : ℕ) (positive : 0<p) :
    Prefix d (d+p*(2*a+1)) R ↔ Prefix d (d+p) R := by
  rw [clock_iff,clock_iff]
  constructor
  · intro oddPeriod
    obtain ⟨L,hL⟩ := eventual_dyadic R
    have stable := (clock_iff L (2^R) R).mp hL
    have late (n : ℕ) (enough : L ≤ n) : word d R (n+2^R)=word d R n := by
      funext r
      have eq := congrFun (stable (d+n-L)) r
      change trace (L+(d+n-L+2^R)) r.val=trace (L+(d+n-L)) r.val at eq
      change trace (d+(n+2^R)) r.val=trace (d+n) r.val
      rwa [show L+(d+n-L+2^R)=d+(n+2^R) by omega,
        show L+(d+n-L)=d+n by omega] at eq
    have dyadic := recover (Nat.mul_pos positive (by omega)) oddPeriod L late
    apply cancel a R p oddPeriod
    simpa only [Nat.mul_comm p (2^R)] using multiple dyadic p
  · intro h
    simpa only [Nat.mul_comm (2*a+1) p] using multiple h (2*a+1)

/-- The eventual sharp western disagreement age depends only on the
power of two dividing a positive spacing. -/
theorem cutoff_odd_factor (p a : ℕ) (positive : 0<p) :
    cutoff (p*(2*a+1)) (Nat.mul_pos positive (by omega)) = cutoff p positive := by
  let q := p*(2*a+1)
  have hq : 0<q := Nat.mul_pos positive (by omega)
  obtain ⟨D,short⟩ := eventually_exact p positive
  obtain ⟨E,long⟩ := eventually_exact q hq
  let d := max D E
  have hs := short d (le_max_left D E)
  have hl := long d (le_max_right D E)
  change cutoff q hq = cutoff p positive
  rcases lt_trichotomy (cutoff q hq) (cutoff p positive) with less | equal | more
  · have small : Prefix d (d+p) (cutoff q hq) :=
      fun r hr => (hs r (by omega)).mpr (by omega)
    have large := (window_odd_factor d p a _ positive).mpr small
    exact False.elim (Nat.lt_irrefl _ ((hl _ (Nat.le_refl _)).mp (large _ (Nat.le_refl _))))
  · exact equal
  · have large : Prefix d (d+q) (cutoff p positive) :=
      fun r hr => (hl r (by omega)).mpr (by omega)
    have small := (window_odd_factor d p a _ positive).mp large
    exact False.elim (Nat.lt_irrefl _ ((hs _ (Nat.le_refl _)).mp (small _ (Nat.le_refl _))))

/-- The different stabilized western mismatch ages distinguish exactly the
two-adic orders of positive spacings. -/
theorem cutoff_classifies (i j a b : ℕ) :
    cutoff (2^i*(2*a+1)) (Nat.mul_pos (Nat.two_pow_pos _) (by omega)) =
      cutoff (2^j*(2*b+1)) (Nat.mul_pos (Nat.two_pow_pos _) (by omega)) ↔ i=j := by
  have increasing : StrictMono (fun k : ℕ => cutoff (2^k) (Nat.two_pow_pos k)) := by
    apply strictMono_nat_of_lt_succ
    intro k
    simpa only [Nat.pow_succ,Nat.mul_comm (2^k) 2] using
      cutoff_double_strict (2^k) (Nat.two_pow_pos k)
  rw [cutoff_odd_factor (2^i) a (Nat.two_pow_pos _),
    cutoff_odd_factor (2^j) b (Nat.two_pow_pos _)]
  exact ⟨fun h => increasing.injective h, fun h => by cases h; rfl⟩

end W51.WesternOddScales
