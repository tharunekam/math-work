import Init

/-! Recovering the underlying parameter from a quadratic ruler difference.
The unit hypothesis is a Bézout identity for the nonzero step modulo an
odd prime. -/

namespace SidonRows

theorem multiple_in_open_interval {q z k : Int} (hq : 0 < q)
    (lo : -q < z) (hi : z < q) (eqn : z = q*k) : z = 0 := by
  by_cases pos : 1 ≤ k
  · have h := Int.mul_le_mul_of_nonneg_left pos (by omega : 0 ≤ q)
    rw [Int.mul_one] at h
    omega
  by_cases neg : k ≤ -1
  · have h := Int.mul_le_mul_of_nonneg_left neg (by omega : 0 ≤ q)
    simp at h
    omega
  have zero : k = 0 := by omega
  simpa [zero] using eqn

/-- Equality of differences recovers the signed digit and the high part. -/
theorem same_digit {s a b h t : Int} (hs : 0 < s)
    (hlo : -s < h) (hhi : h < s) (tlo : -s < t) (thi : t < s)
    (eqn : 2*s*a + h = 2*s*b + t) : h = t ∧ a = b := by
  have hmul : t-h = (2*s)*(a-b) := by rw [Int.mul_sub]; omega
  have hz := multiple_in_open_interval (q := 2*s) (z := t-h) (k := a-b)
    (by omega) (by omega) (by omega) hmul
  have heq : h = t := by omega
  have hzero : (2*s)*(a-b) = 0 := by omega
  by_cases lt : a < b
  · have hneg := Int.mul_neg_of_pos_of_neg (by omega : (0 : Int) < 2*s) (by omega : a-b < 0)
    omega
  by_cases gt : b < a
  · have hpos := Int.mul_pos (by omega : (0 : Int) < 2*s) (by omega : 0 < a-b)
    omega
  exact ⟨heq, by omega⟩

/-- Equal differences of square residues at a common invertible step
recover the bases in the canonical residue range. -/
theorem quadratic_base {p h z w r₀ r₁ s₀ s₁ k₀ k₁ l₀ l₁ : Int}
    (hp : 0 < p) (hz : 0 ≤ z ∧ z < p) (hw : 0 ≤ w ∧ w < p)
    (unit : ∃ u v : Int, u*(2*h) + v*p = 1)
    (z₀ : z*z = p*k₀+r₀) (z₁ : (z+h)*(z+h) = p*k₁+r₁)
    (w₀ : w*w = p*l₀+s₀) (w₁ : (w+h)*(w+h) = p*l₁+s₁)
    (same : r₁-r₀ = s₁-s₀) : z = w := by
  obtain ⟨u, v, huv⟩ := unit
  let c := k₁-k₀-l₁+l₀
  have diff : (2*h)*(z-w) = p*c := by dsimp [c]; grind
  have mult : z-w = p*(u*c+v*(z-w)) := calc
    z-w = (u*(2*h)+v*p)*(z-w) := by rw [huv, Int.one_mul]
    _ = u*((2*h)*(z-w)) + v*p*(z-w) := by grind
    _ = p*(u*c+v*(z-w)) := by rw [diff]; grind
  have := multiple_in_open_interval hp (by omega : -p < z-w) (by omega : z-w < p) mult
  omega

end SidonRows

/-!
# Recovering an older interval across the two quadratic rulers

If two actual integer ruler differences coincide, their leading digits
fix the old step. Modular cancellation then gives the translate of the
old interval. The unit assumption is a Bézout identity for 2*m*h.
-/

namespace SidonSeam

def oldRuler (q u : Int) : Int := 2*q*u + (u*u)%q

def newRuler (q m x : Int) : Int := 2*q*m*x + (m*x*x)%q

private theorem residue_gap {q : Int} (hq : 0 < q) (a b : Int) :
    -q < a%q-b%q ∧ a%q-b%q < q := by
  have ha := Int.emod_nonneg a (show q ≠ 0 by omega)
  have hb := Int.emod_nonneg b (show q ≠ 0 by omega)
  have ha' := Int.emod_lt_of_pos a hq
  have hb' := Int.emod_lt_of_pos b hq
  omega

private theorem residue_lift {q a b c d : Int} (eqn : a%q-b%q = c%q-d%q) :
    a-b-(c-d) = q*(a/q-b/q-c/q+d/q) := by
  have a' := Int.emod_add_mul_ediv a q
  have b' := Int.emod_add_mul_ediv b q
  have c' := Int.emod_add_mul_ediv c q
  have d' := Int.emod_add_mul_ediv d q
  grind only

/-- The step follows from ordinary equality, without a primality or unit
hypothesis. The second conclusion records equality of the residue gaps. -/
theorem recover_step {q m x u h k : Int} (hq : 0 < q)
    (same : newRuler q m (x+h)-newRuler q m x = oldRuler q (u+k)-oldRuler q u) :
    k = m*h ∧
      (m*(x+h)*(x+h))%q-(m*x*x)%q = ((u+k)*(u+k))%q-(u*u)%q := by
  obtain ⟨lo, hi⟩ := residue_gap hq (m*(x+h)*(x+h)) (m*x*x)
  obtain ⟨lo', hi'⟩ := residue_gap hq ((u+k)*(u+k)) (u*u)
  have digits :
      2*q*(m*h) + ((m*(x+h)*(x+h))%q-(m*x*x)%q) =
      2*q*k + (((u+k)*(u+k))%q-(u*u)%q) := by
    unfold newRuler oldRuler at same
    grind only
  obtain ⟨residues, steps⟩ := SidonRows.same_digit hq lo hi lo' hi' digits
  exact ⟨steps.symm, residues⟩

/-- For odd multiplier m=2*s+1, u is congruent to x-s*h modulo q.
The integer t allows both signs of the possible wrap. -/
theorem recover_interval {q m s x u h k : Int} (hq : 0 < q)
    (odd : m = 2*s+1) (unit : ∃ a b : Int, a*(2*m*h)+b*q = 1)
    (same : newRuler q m (x+h)-newRuler q m x = oldRuler q (u+k)-oldRuler q u) :
    k = m*h ∧ ∃ t : Int, u = x-s*h+t*q := by
  obtain ⟨step, residues⟩ := recover_step hq same
  subst k
  refine ⟨rfl, ?_⟩
  let c := ((u+m*h)*(u+m*h))/q-(u*u)/q-(m*(x+h)*(x+h))/q+(m*x*x)/q
  have product : (2*m*h)*(u-(x-s*h)) = q*c := calc
    _ = (u+m*h)*(u+m*h)-u*u-(m*(x+h)*(x+h)-m*x*x) := by rw [odd]; grind only
    _ = q*c := residue_lift residues.symm
  obtain ⟨a, b, ab⟩ := unit
  let t := a*c+b*(u-(x-s*h))
  have multiple : u-(x-s*h) = q*t := calc
    _ = (a*(2*m*h)+b*q)*(u-(x-s*h)) := by rw [ab, Int.one_mul]
    _ = a*((2*m*h)*(u-(x-s*h)))+b*q*(u-(x-s*h)) := by grind only
    _ = q*t := by rw [product]; dsimp [t]; grind only
  exact ⟨t, by rw [Int.mul_comm t q]; omega⟩

/-- The recovered wrap in the division notation of the seam argument. -/
theorem recover_half_step {q m x u h k : Int} (hq : 0 < q)
    (odd : ∃ s : Int, m = 2*s+1)
    (unit : ∃ a b : Int, a*(2*m*h)+b*q = 1)
    (same : newRuler q m (x+h)-newRuler q m x = oldRuler q (u+k)-oldRuler q u) :
    k = m*h ∧ ∃ t : Int, u = x-((m-1)*h)/2+t*q := by
  obtain ⟨s, hs⟩ := odd
  obtain ⟨step, t, ht⟩ := recover_interval hq hs unit same
  have half : (m-1)*h/2 = s*h := by
    apply Int.ediv_eq_of_eq_mul_left (by decide)
    rw [hs]
    grind only
  exact ⟨step, t, by rwa [half]⟩

end SidonSeam

/-!
# The Bézout unit for the seam construction

A balanced trial-division certificate and an integer form of Euclid's
algorithm prove the cancellation hypothesis for every allowed step.
-/

namespace SidonSeam

/-- Check an interval of 2^depth potential divisors beginning at start. -/
private def excludes (q : Nat) : Nat → Nat → Bool
  | 0, start => q % start != 0
  | depth+1, start =>
    excludes q depth start && excludes q depth (start+2^depth)

private theorem excludes_sound {q depth start d : Nat} (pass : excludes q depth start = true)
    (lo : start ≤ d) (hi : d < start+2^depth) : q%d ≠ 0 := by
  induction depth generalizing start with
  | zero =>
    have eq : start = d := by simp at hi; omega
    simpa [excludes, eq] using pass
  | succ n ih =>
    simp only [excludes, Bool.and_eq_true] at pass
    rw [Nat.pow_succ] at hi
    by_cases half : d < start+2^n
    · exact ih pass.1 lo half
    · exact ih pass.2 (by omega) (by omega)

set_option maxHeartbeats 1000000 in
private theorem checked_interval : excludes 27511871 13 2 = true := by decide

/-- The concrete modulus has no positive divisors other than 1 and itself. -/
theorem seam_modulus_divisors {d : Nat} (dvd : d ∣ 27511871) : d=1 ∨ d=27511871 := by
  obtain ⟨e, product⟩ := dvd
  by_cases one : d = 1
  · exact Or.inl one
  by_cases other : e = 1
  · right; simpa [other] using product.symm
  have dpos : 1 < d := by
    by_cases zero : d = 0
    · simp [zero] at product
    · omega
  have epos : 1 < e := by
    by_cases zero : e = 0
    · simp [zero] at product
    · omega
  have small : d < 5246 ∨ e < 5246 := by
    by_cases hd : d < 5246
    · exact Or.inl hd
    by_cases he : e < 5246
    · exact Or.inr he
    have bound := Nat.mul_le_mul (show 5246 ≤ d by omega) (show 5246 ≤ e by omega)
    omega
  exfalso
  rcases small with hd | he
  · have checked := excludes_sound (d := d) checked_interval (by omega) (by omega)
    exact checked (Nat.mod_eq_zero_of_dvd ⟨e, product⟩)
  · have checked := excludes_sound (d := e) checked_interval (by omega) (by omega)
    exact checked (Nat.mod_eq_zero_of_dvd ⟨d, by simpa [Nat.mul_comm] using product⟩)

/-- Euclidean descent yields integer coefficients for the natural gcd. -/
private theorem bezout (a b : Nat) :
    ∃ u v : Int, u*(a : Int)+v*(b : Int) = (a.gcd b : Int) := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases zero : a = 0
    · subst a; exact ⟨0, 1, by simp⟩
    have smaller := Nat.mod_lt b (show 0 < a by omega)
    obtain ⟨u, v, eqn⟩ := ih (b%a) smaller a
    refine ⟨v-u*((b/a : Nat) : Int), u, ?_⟩
    have div := congrArg (fun n : Nat => (n : Int)) (Nat.mod_add_div b a)
    simp only [Int.natCast_add, Int.natCast_mul] at div
    rw [Nat.gcd_rec]
    grind only

/-- Every positive step below the actual prime has the unit required by
recover_interval, including steps that cannot occur in the selected rows. -/
theorem concrete_seam_unit {h : Int} (lo : 1 ≤ h) (hi : h < 27511871) :
    ∃ a b : Int, a*(2*100117*h)+b*27511871=1 := by
  have hlo : 0 < h.toNat := by omega
  have hhi : h.toNat < 27511871 := by omega
  have dvd := Nat.gcd_dvd_left h.toNat 27511871
  have gOne : h.toNat.gcd 27511871 = 1 := by
    rcases seam_modulus_divisors (Nat.gcd_dvd_right h.toNat 27511871) with one | full
    · exact one
    · rw [full] at dvd
      have := Nat.le_of_dvd hlo dvd
      omega
  obtain ⟨u, v, eqn⟩ := bezout h.toNat 27511871
  rw [gOne, Int.toNat_of_nonneg (show 0 ≤ h by omega)] at eqn
  refine ⟨8706537*u, v-63367*u*h, ?_⟩
  change u*h + v*27511871 = 1 at eqn
  grind only

/-- Shared ordinary differences at the actual parameters recover the old
label interval, with every number-theoretic hypothesis discharged. -/
theorem concrete_seam_recovery {x u h k : Int} (lo : 1 ≤ h) (hi : h < 27511871)
    (same : newRuler 27511871 100117 (x+h) - newRuler 27511871 100117 x =
      oldRuler 27511871 (u+k)-oldRuler 27511871 u) :
    k=100117*h ∧ ∃ t : Int, u=x-50058*h+t*27511871 := by
  exact recover_interval (by decide) (by decide) (concrete_seam_unit lo hi) same

end SidonSeam
