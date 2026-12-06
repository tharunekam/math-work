import W51ForcedPacked
import W51ForcedDensity

/-! Sampling finite initial rows in an arbitrary arithmetic progression.
For odd m, adding 2^t m preserves all observed cells before age t and
flips the boundary at t. This is the time/space first-discrepancy
identity for the standard driven western half, in integer coordinates. -/
namespace W51.ForcedArithmeticLines

open W51.ForcedHalf W51.ForcedPacked

private theorem low (n m t j : Nat) (hj : j<t) :
    (2^t*m+n).testBit j=n.testBit j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2^t*(m+1)+n=2^t+(2^t*m+n) by rw [Nat.mul_succ]; omega,
      Nat.testBit_two_pow_add_gt hj,ih]

theorem first_on_line (w : Nat → Bool) (n m t : Nat) (odd : m%2=1) :
    (∀ i, i<t → cells w n i 0=cells w (2^t*m+n) i 0) ∧
    cells w n t 0≠cells w (2^t*m+n) t 0 := by
  have first : First (cells w n 0) (cells w (2^t*m+n) 0) t := by
    constructor
    · intro j hj
      exact (low n m t j hj).symm
    · change n.testBit t≠(2^t*m+n).testBit t
      rw [Nat.testBit_mul_two_pow_add_eq,odd]
      cases n.testBit t <;> decide
  simpa only [Nat.zero_add] using first_observation
    (physical w n) (physical w (2^t*m+n)) t 0 first

def keep (w : Nat → Bool) (n e : Nat) : Nat → Bool
  | 0 => true
  | h+1 => keep w n e h && (!w (e+h) || (cells w n (e+h) 0 != w (e+h+1)))

private theorem keep_eq (w : Nat → Bool) (n v e h : Nat)
    (same : ∀ i, i<e+h → cells w n i 0=cells w v i 0) :
    keep w n e h=keep w v e h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [keep,keep,ih (fun i hi => same i (by omega)),same (e+h) (by omega)]

/-- Sum of f over the ordinary indices 0 through n-1. -/
def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => total f k+f k

theorem total_add (f : Nat → Nat) (b k : Nat) :
    total f (b+k)=total f b+total (fun i => f (b+i)) k := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    change total f (b+k)+f (b+k)=total f b+(total (fun i => f (b+i)) k+f (b+k))
    rw [ih,Nat.add_assoc]

theorem total_pairs (f g v : Nat → Nat) (b k : Nat)
    (eq : ∀ i, i<k → f i+g i=b*v i) :
    total f k+total g k=b*total v k := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    change total f k+f k+(total g k+g k)=b*(total v k+v k)
    rw [Nat.mul_add,←ih (fun i hi => eq i (by omega)),←eq k (by omega)]
    omega

def whitesOn (w : Nat → Bool) (e : Nat) : Nat → Nat
  | 0 => 0
  | h+1 => if w (e+h) then whitesOn w e h else whitesOn w e h+1

private theorem pair_sum (w : Nat → Bool) (a e m h k : Nat) (odd : m%2=1) :
    (keep w (a+(2^e*m)*k) e (h+1)).toNat+
    (keep w (a+(2^e*m)*(2^h+k)) e (h+1)).toNat=
    (if w (e+h) then 1 else 2)*(keep w (a+(2^e*m)*k) e h).toNat := by
  let n := a+(2^e*m)*k
  have step : a+(2^e*m)*(2^h+k)=2^(e+h)*m+n := by
    simp only [n,Nat.pow_add,Nat.mul_add]
    rw [Nat.mul_right_comm (2^e) m (2^h)]
    omega
  rw [step]
  change (keep w n e (h+1)).toNat+(keep w (2^(e+h)*m+n) e (h+1)).toNat=_
  obtain ⟨earlier,flip⟩ := first_on_line w n m (e+h) odd
  have agree := keep_eq w n (2^(e+h)*m+n) e h earlier
  change (keep w n e h && (!w (e+h) || (cells w n (e+h) 0 != w (e+h+1)))).toNat+
    (keep w (2^(e+h)*m+n) e h &&
      (!w (e+h) || (cells w (2^(e+h)*m+n) (e+h) 0 != w (e+h+1)))).toNat=
    (if w (e+h) then 1 else 2)*(keep w n e h).toNat
  rw [←agree]
  cases keep w n e h <;> cases w (e+h) <;> cases w (e+h+1) <;>
    cases x : cells w n (e+h) 0 <;> cases y : cells w (2^(e+h)*m+n) (e+h) 0 <;>
    simp_all

/-- Every interval of 2^h equally spaced seeds with stride 2^e*m,
m odd, has exactly 2^(number of white phases) survivors of the
black-time tests at ages e through e+h-1. The starting seed a is
arbitrary, including intervals arbitrarily far along the line. -/
theorem exact_interval (w : Nat → Bool) (a e m h : Nat) (odd : m%2=1) :
    total (fun k => (keep w (a+(2^e*m)*k) e h).toNat) (2^h)=2^(whitesOn w e h) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    let score (k : Nat) := (keep w (a+(2^e*m)*k) e (h+1)).toNat
    let old (k : Nat) := (keep w (a+(2^e*m)*k) e h).toNat
    let factor : Nat := if w (e+h) then 1 else 2
    have both := total_pairs score (fun k => score (2^h+k)) old factor (2^h)
      (fun k _ => pair_sum w a e m h k odd)
    have width : 2^(h+1)=2^h+2^h := by rw [Nat.pow_succ]; omega
    change total score (2^(h+1))=2^(whitesOn w e (h+1))
    rw [width,total_add,both]
    change factor*total (fun k => (keep w (a+(2^e*m)*k) e h).toNat) (2^h)=_
    rw [ih]
    cases b : w (e+h) <;> simp [factor,b,whitesOn,Nat.pow_succ,Nat.mul_comm]

private theorem gate_true (b x y : Bool) :
    (!b || (x != y))=true ↔ (b=true → x≠y) := by
  cases b <;> cases x <;> cases y <;> decide

theorem keep_true_iff (w : Nat → Bool) (n e h : Nat) :
    keep w n e h=true ↔ ∀ t, e≤t → t<e+h → w t=true → cells w n t 0≠w (t+1) := by
  induction h with
  | zero =>
    constructor
    · intro _ t lo hi; omega
    · intro _; rfl
  | succ h ih =>
    simp only [keep,Bool.and_eq_true_iff,ih,gate_true]
    constructor
    · rintro ⟨old,last⟩ t lo hi on
      by_cases earlier : t<e+h
      · exact old t lo earlier on
      · have atEnd : t=e+h := by omega
        subst t
        exact last on
    · intro all
      exact ⟨fun t lo hi => all t lo (by omega),all (e+h) (by omega) (by omega)⟩

private theorem shifted_whites (w : Nat → Bool) (e h : Nat) :
    whitesOn w e h=W51.ForcedRanks.whites (fun t => w (e+t)) h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [whitesOn,W51.ForcedRanks.whites,ih]

private theorem repeat_at (w : Nat → Bool) (p : Nat) (period : ∀ t, w (t+p)=w t)
    (a k : Nat) : w (a+k*p)=w a := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul,←Nat.add_assoc,period,ih]

/-- Across every arithmetic progression, in every block of 2^h
consecutive indices, at most one seed in 2^floor(h/p) avoids the tested
black phases. The estimate is uniform in the base, including blocks
translated arbitrarily far along a fixed progression. -/
theorem uniform_fraction (w : Nat → Bool) (p a e m h : Nat) (positive : 0<p)
    (period : ∀ t, w (t+p)=w t) (black : ∃ t, w t=true) (odd : m%2=1) :
    2^(h/p)*total (fun k => (keep w (a+(2^e*m)*k) e h).toNat) (2^h)≤2^h := by
  have shifted (t : Nat) : w (e+(t+p))=w (e+t) := by
    rw [←Nat.add_assoc,period]
  obtain ⟨s,hs⟩ := black
  have far : e≤s+e*p := by
    cases p with
    | zero => omega
    | succ u => rw [Nat.mul_succ]; omega
  have again : w (e+(s+e*p-e))=true := by
    rw [show e+(s+e*p-e)=s+e*p by omega,repeat_at w p period,hs]
  rw [exact_interval w a e m h odd,shifted_whites]
  exact W51.ForcedDensity.fraction_bound (fun t => w (e+t)) p positive shifted
    ⟨s+e*p-e,again⟩ h

#print axioms total_add
#print axioms total_pairs
#print axioms first_on_line
#print axioms keep_true_iff
#print axioms uniform_fraction
#print axioms exact_interval
end W51.ForcedArithmeticLines
