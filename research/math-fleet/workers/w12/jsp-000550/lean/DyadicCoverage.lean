import ExactScaleList
import CollisionApproximation
import DeterminantStrip

/-! Reusable bounded-height certificate on dyadic blocks of reduced denominators. -/
namespace JSP550Dyadic
open JSP550Exact JSP550Collision JSP550Strip Finset

structure Hint where
  p : ℤ
  q : ℤ
  inv : ℤ
  deriving Repr

def allInts (lo hi : ℤ) (f : ℤ → Bool) : Bool :=
  (List.range (hi-lo+1).toNat).all fun j => f (lo+j)

private theorem allInts_sound {lo hi v : ℤ} {f : ℤ → Bool}
    (h : allInts lo hi f = true) (hlo : lo ≤ v) (hhi : v ≤ hi) : f v = true := by
  have hj : (v-lo).toNat < (hi-lo+1).toNat := by omega
  have hh := List.all_eq_true.mp h (v-lo).toNat (List.mem_range.mpr hj)
  rwa [show lo+((v-lo).toNat:ℤ) = v by omega] at hh

def cell (L S p q : ℤ) : Bool :=
  let e := L*q-S*p
  if 0 ≤ p ∧ 0 < q ∧ e*q < S*2 ∧ -q < e then good p.toNat q.toNat else true

def line (L S Q E : ℤ) (h : Hint) (t : ℤ) : Bool :=
  let first := Q + ((-t*h.inv-Q)%h.q)
  allInts 0 ((E-first)/h.q) fun j =>
    let q := first+j*h.q
    cell L S ((h.p*q+t)/h.q) q

def block (L S Q E : ℤ) (h : Hint) : Bool :=
  let θ := L*h.q - S*h.p
  let margin := ceilDiv (h.q*S*2) Q
  let lo := ceilDiv (min (θ*Q) (θ*E)-margin) S
  let hi := (max (θ*Q) (θ*E)+h.q*E)/S
  decide (0 < h.q ∧ (h.p*h.inv)%h.q = 1%h.q) && allInts lo hi (line L S Q E h)

/-- A closed positive block result establishes the scale certificate on
every rational direction in its integer strip. Large numerators, denominators,
and negative determinant values are covered by integer arithmetic. -/
theorem block_sound {L S Q E p q : ℤ} {h : Hint} (hb : block L S Q E h = true)
    (hS : 0 < S) (hQ : 0 < Q) (hp : 0 ≤ p) (hlo : Q ≤ q) (hhi : q ≤ E)
    (he : (L*q-S*p)*q < S*2) (hne : -q < L*q-S*p) : good p.toNat q.toNat = true := by
  obtain ⟨hchk,hall⟩ := Bool.and_eq_true_iff.mp hb
  obtain ⟨hqc,hiv⟩ := of_decide_eq_true hchk
  have hmod : h.p*h.inv ≡ 1 [ZMOD h.q] := hiv
  let t := h.q*p-h.p*q
  obtain ⟨htlo,hthi,_,_⟩ := determinant_enclosure hS (by decide : (0:ℤ)<2)
    hQ hlo hhi hqc he hne (p₀ := h.p)
  have hline := allInts_sound hall htlo hthi
  have hr := denominator_residue hmod (show t = h.q*p-h.p*q by rfl)
  obtain ⟨j,hj⟩ := on_progression hqc hlo hr
  let first := Q+((-t*h.inv-Q)%h.q)
  change q = first+(j:ℤ)*h.q at hj
  have hjhi : (j:ℤ) ≤ (E-first)/h.q := by
    apply (Int.le_ediv_iff_mul_le hqc).mpr
    omega
  change allInts 0 ((E-first)/h.q)
    (fun k => cell L S ((h.p*(first+k*h.q)+t)/h.q) (first+k*h.q)) = true at hline
  have hv := allInts_sound hline (Int.natCast_nonneg j) hjhi
  have hrec : (h.p*q+t)/h.q = p := by
    rw [show h.p*q+t = h.q*p by dsimp [t]; ring, Int.mul_ediv_cancel_left _ hqc.ne']
  change cell L S ((h.p*(first+(j:ℤ)*h.q)+t)/h.q) (first+(j:ℤ)*h.q) = true at hv
  rw [← hj, hrec] at hv
  simpa only [cell, if_pos (And.intro hp (And.intro (hQ.trans_le hlo) (And.intro he hne)))] using hv

def cover (L S : ℤ) : ℤ → List Hint → Bool
  | _, [] => true
  | Q, h::rest => block L S Q (2*Q-1) h && cover L S (2*Q) rest

theorem cover_sound {L S Q p q : ℤ} {hs : List Hint} (hc : cover L S Q hs = true)
    (hS : 0 < S) (hQ : 0 < Q) (hp : 0 ≤ p) (hlo : Q ≤ q) (hhi : q < Q*2^hs.length)
    (he : (L*q-S*p)*q < S*2) (hne : -q < L*q-S*p) : good p.toNat q.toNat = true := by
  induction hs generalizing Q with
  | nil =>
    simp only [List.length_nil, pow_zero, mul_one] at hhi
    omega
  | cons h rest ih =>
    obtain ⟨hb,ht⟩ := Bool.and_eq_true_iff.mp hc
    by_cases hr : q < 2*Q
    · exact block_sound hb hS hQ hp hlo (by omega) he hne
    · apply ih ht (by omega) (by omega)
      simp only [List.length_cons, pow_succ] at hhi
      convert hhi using 1
      ring

/-- A collision determines an irrational root and an integer strip for
*every* sufficiently narrow supplied rational isolating interval. -/
theorem collision_strip {n m d p q : ℕ} (hnm : n < m) (heq : lcmInterval m 5 = lcmInterval n 5)
    (hdq : d*q = n+3) (hdp : d*p = m+3) :
    ∃ r : ℝ, admissible r ∧ ∀ L S : ℤ, 0 < S →
      (L:ℝ)/(S:ℝ) < fifthRoot r → fifthRoot r < ((L:ℝ)+1)/(S:ℝ) →
      (L*q-S*p)*(q:ℤ) < S*2 ∧ -(q:ℤ) < L*q-S*p := by
  obtain ⟨r,hr,_,hp,he⟩ := collision_approximation hnm heq
  refine ⟨r,hr,?_⟩
  intro L S hS hLo hHi
  have hd : d ≠ 0 := by intro h; simp [h] at hdq
  have hq : q ≠ 0 := by intro h; simp [h] at hdq
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd
  have hq' : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
  have hx : (d:ℝ)*q = (n:ℝ)+3 := by exact_mod_cast hdq
  have hy : (d:ℝ)*p = (m:ℝ)+3 := by exact_mod_cast hdp
  have hrat : ((m:ℝ)+3)/((n:ℝ)+3) = (p:ℝ)/q := by
    rw [← hx, ← hy, mul_div_mul_left _ _ hd']
  rw [hrat] at hp he
  have hqle : q ≤ n+3 := by
    rw [← hdq]; simpa only [one_mul] using Nat.mul_le_mul_right q (show 1≤d by omega)
  have hqle' : (q:ℝ) ≤ (n:ℝ)+3 := by exact_mod_cast hqle
  have hden : (2:ℝ)/((n:ℝ)+3)^2 ≤ 2/(q:ℝ)^2 := by gcongr
  apply strip_error (α := fifthRoot r) (L := L) (S := S) (C := 2) (p := p) (q := q) hS (by omega)
  · exact hLo
  · exact hHi
  · simpa only [Int.cast_natCast] using hp
  · simpa only [Int.cast_natCast, Int.cast_ofNat] using he.trans_le hden

theorem disjoint_of_covers {H : ℕ} (hcert : ∀ r : ℝ, admissible r →
    ∃ (L S : ℤ) (hs : List Hint), 0 < S ∧ (L:ℝ)/(S:ℝ) < fifthRoot r ∧
      fifthRoot r < ((L:ℝ)+1)/(S:ℝ) ∧ cover L S 1 hs = true ∧ (H:ℤ) < 2^hs.length)
    {n m : ℕ} (hsep : n+5 ≤ m) (hden : (n+3)/((n+3).gcd (m+3)) ≤ H) :
    lcmInterval m 5 ≠ lcmInterval n 5 := by
  intro heq
  let d := (n+3).gcd (m+3)
  let p := (m+3)/d
  let q := (n+3)/d
  have hdq : d*q = n+3 := (Nat.mul_comm _ _).trans (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _))
  have hdp : d*p = m+3 := (Nat.mul_comm _ _).trans (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _))
  have hq : q ≠ 0 := by intro h; simp [h] at hdq
  have hqH : q ≤ H := hden
  obtain ⟨r,hr,hstrip⟩ := collision_strip (by omega) heq hdq hdp
  obtain ⟨L,S,hs,hS,hLo,hHi,hcov,hht⟩ := hcert r hr
  obtain ⟨he,hne⟩ := hstrip L S hS hLo hHi
  have hql : (1:ℤ) ≤ (q:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hq
  have hqu : (q:ℤ) < 1 * 2 ^ hs.length := by simpa using (show (q:ℤ) ≤ H by exact_mod_cast hqH).trans_lt hht
  have hgood := cover_sound hcov hS (by decide) (Int.natCast_nonneg p) hql hqu he hne
  simp only [Int.toNat_natCast] at hgood
  exact good_sound hgood hsep hdq hdp heq

#print axioms block_sound
#print axioms cover_sound
#print axioms disjoint_of_covers

end JSP550Dyadic
