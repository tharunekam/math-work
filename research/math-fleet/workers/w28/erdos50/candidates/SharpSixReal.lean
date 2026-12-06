import Mathlib
import W28Goal

namespace MathFleet.W28.SharpSix

set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

/-- For a prefix with common denominator d, a point (a,w) represents the
Euler ratio a/d with probability w/d. Extending by p changes d to pd. -/
def extend (xs : List (ℤ × ℕ)) (p : ℕ) : List (ℤ × ℕ) :=
  xs.map (fun a => ((p : ℤ) * a.1, (p - 1) * a.2)) ++
  xs.map (fun a => (((p - 1 : ℕ) : ℤ) * a.1, a.2))

def denominator : ℤ := 510510

/-- Multiplication by 64 expresses a window of width 1/64 in common coordinates. -/
def atoms : List (ℤ × ℕ) :=
  let base := ([2, 3, 5, 7, 11, 13, 17] : List ℕ).foldl extend [(1, 1)]
  base.map (fun a => (64 * a.1, a.2))

def intervalMass (lo hi : ℤ) : List (ℤ × ℕ) → ℕ
  | [] => 0
  | a :: rest =>
      (if lo ≤ a.1 ∧ a.1 < hi then a.2 else 0) + intervalMass lo hi rest

def binWeight (z j : ℤ) : ℕ :=
  intervalMass (z + j * denominator) (z + (j + 1) * denominator) atoms

private theorem intervalMass_mono (xs : List (ℤ × ℕ)) {lo hi outerLo outerHi : ℤ}
    (hlo : outerLo ≤ lo) (hhi : hi ≤ outerHi) :
    intervalMass lo hi xs ≤ intervalMass outerLo outerHi xs := by
  induction xs with
  | nil => simp [intervalMass]
  | cons a rest ih =>
    simp only [intervalMass]
    apply Nat.add_le_add _ ih
    by_cases h : lo ≤ a.1 ∧ a.1 < hi
    · have ho : outerLo ≤ a.1 ∧ a.1 < outerHi :=
        ⟨hlo.trans h.1, lt_of_lt_of_le h.2 hhi⟩
      simp [h, ho]
    · simp [h]

/-- On the entire closed interval, the outer small-bin mass is an upper
bound and the inner large-bin mass is a lower bound. The inner interval
may be empty, which gives mass zero by the same definition. -/
private theorem cover_row (z l r i j : ℤ) (hl : l ≤ z) (hr : z ≤ r)
    (hi : -4 ≤ i ∧ i ≤ 3) (hj : -4 ≤ j ∧ j ≤ 3)
    (hcert : 499 * intervalMass (l + i * denominator)
          (r + (i + 1) * denominator) atoms ≤
        15 * intervalMass (r + j * denominator) (l + (j + 1) * denominator) atoms) :
    ∃ i j : ℤ, -4 ≤ i ∧ i ≤ 3 ∧ -4 ≤ j ∧ j ≤ 3 ∧
      499 * binWeight z i ≤ 15 * binWeight z j := by
  have hsmall : binWeight z i ≤ intervalMass (l + i * denominator)
      (r + (i + 1) * denominator) atoms := by
    unfold binWeight
    apply intervalMass_mono atoms
    · exact add_le_add hl le_rfl
    · exact add_le_add hr le_rfl
  have hlarge : intervalMass (r + j * denominator)
      (l + (j + 1) * denominator) atoms ≤ binWeight z j := by
    unfold binWeight
    apply intervalMass_mono atoms
    · exact add_le_add hr le_rfl
    · exact add_le_add hl le_rfl
  exact ⟨i, j, hi.1, hi.2, hj.1, hj.2,
    (Nat.mul_le_mul_left 499 hsmall).trans (hcert.trans (Nat.mul_le_mul_left 15 hlarge))⟩

theorem sharp_six :
    (∀ z : ℤ, 40 * denominator ≤ z → z ≤ 56 * denominator →
      ∃ i j : ℤ, -4 ≤ i ∧ i ≤ 3 ∧ -4 ≤ j ∧ j ≤ 3 ∧
        499 * binWeight z i ≤ 15 * binWeight z j) ∧
    ([-4, -3, -2, -1, 0, 1, 2, 3] : List ℤ).map (binWeight 24074577) =
      [3992, 120, 128, 2400, 2000, 1440, 1536, 1328] := by
  constructor
  · intro z hlo hhi
    change 20420400 ≤ z at hlo
    change z ≤ 28588560 at hhi
    by_cases h1 : z ≤ 20760740
    · exact cover_row z 20420400 20760740 1 2 hlo h1
        (by decide) (by decide) (by decide +kernel)
    by_cases h2 : z ≤ 21271250
    · exact cover_row z 20760741 21271250 0 1 (by omega) h2
        (by decide) (by decide) (by decide +kernel)
    by_cases h3 : z ≤ 21781760
    · exact cover_row z 21271251 21781760 (-1) 0 (by omega) h3
        (by decide) (by decide) (by decide +kernel)
    by_cases h4 : z ≤ 22292270
    · exact cover_row z 21781761 22292270 (-2) (-1) (by omega) h4
        (by decide) (by decide) (by decide +kernel)
    by_cases h5 : z ≤ 22802780
    · exact cover_row z 22292271 22802780 (-3) (-2) (by omega) h5
        (by decide) (by decide) (by decide +kernel)
    by_cases h6 : z ≤ 23313290
    · exact cover_row z 22802781 23313290 (-4) (-3) (by omega) h6
        (by decide) (by decide) (by decide +kernel)
    by_cases h7 : z ≤ 23761920
    · exact cover_row z 23313291 23761920 (-1) (-4) (by omega) h7
        (by decide) (by decide) (by decide +kernel)
    by_cases h8 : z ≤ 24011310
    · exact cover_row z 23761921 24011310 (-2) (-1) (by omega) h8
        (by decide) (by decide) (by decide +kernel)
    by_cases h9 : z ≤ 24160440
    · exact cover_row z 24011311 24160440 (-3) (-4) (by omega) h9
        (by decide) (by decide) (by decide +kernel)
    by_cases h10 : z ≤ 24606582
    · exact cover_row z 24160441 24606582 (-3) 3 (by omega) h10
        (by decide) (by decide) (by decide +kernel)
    by_cases h11 : z ≤ 25117092
    · exact cover_row z 24606583 25117092 (-4) 2 (by omega) h11
        (by decide) (by decide) (by decide +kernel)
    by_cases h12 : z ≤ 25459200
    · exact cover_row z 25117093 25459200 (-1) 1 (by omega) h12
        (by decide) (by decide) (by decide +kernel)
    by_cases h13 : z ≤ 25886070
    · exact cover_row z 25459201 25886070 2 (-1) (by omega) h13
        (by decide) (by decide) (by decide +kernel)
    by_cases h14 : z ≤ 26396580
    · exact cover_row z 25886071 26396580 1 2 (by omega) h14
        (by decide) (by decide) (by decide +kernel)
    by_cases h15 : z ≤ 26907090
    · exact cover_row z 26396581 26907090 0 1 (by omega) h15
        (by decide) (by decide) (by decide +kernel)
    by_cases h16 : z ≤ 27660360
    · exact cover_row z 26907091 27660360 3 (-4) (by omega) h16
        (by decide) (by decide) (by decide +kernel)
    by_cases h17 : z ≤ 28170870
    · exact cover_row z 27660361 28170870 2 3 (by omega) h17
        (by decide) (by decide) (by decide +kernel)
    exact cover_row z 28170871 28588560 1 2 (by omega) hhi
      (by decide) (by decide) (by decide +kernel)
  · decide +kernel

end MathFleet.W28.SharpSix

namespace MathFleet.W28.SharpSix

/-- Every cutoff atom has ratio p/(64*510510) with this scaled integer coordinate p. -/
noncomputable def centreIndex (x : ℝ) : ℤ := ⌈(32672640 : ℝ) * x⌉

noncomputable def windowDensity (x : ℝ) (j : ℤ) : ℝ :=
  64 * (binWeight (centreIndex x) j : ℝ) / 510510

/-- The integer half-open test agrees for every real centre, including crossings. -/
theorem real_atom_membership (x : ℝ) (p j : ℤ) :
    (x + (j : ℝ) / 64 ≤ (p : ℝ) / 32672640 ∧
      (p : ℝ) / 32672640 < x + ((j : ℝ) + 1) / 64) ↔
    (centreIndex x + j * denominator ≤ p ∧
      p < centreIndex x + (j + 1) * denominator) := by
  have left : centreIndex x ≤ p - j * 510510 ↔
      (32672640 : ℝ) * x ≤ ((p - j * 510510 : ℤ) : ℝ) := Int.ceil_le
  have right : p - (j + 1) * 510510 < centreIndex x ↔
      ((p - (j + 1) * 510510 : ℤ) : ℝ) < (32672640 : ℝ) * x := Int.lt_ceil
  push_cast at left right
  change _ ↔ (centreIndex x + j * 510510 ≤ p ∧
    p < centreIndex x + (j + 1) * 510510)
  constructor
  · rintro ⟨hl, hr⟩
    have h₁ := left.mpr (by linarith only [hl])
    have h₂ := right.mpr (by linarith only [hr])
    omega
  · rintro ⟨hl, hr⟩
    have h₁ := left.mp (by omega)
    have h₂ := right.mp (by omega)
    constructor <;> linarith only [h₁, h₂]

private theorem minimax_bound (a b L : ℝ) (hab : 499 * a ≤ 15 * b) :
    (242 / 257 : ℝ) * L ≤ max |a - L| |b - L| := by
  by_contra! h
  have ha := abs_lt.mp ((le_max_left |a-L| |b-L|).trans_lt h)
  have hb := abs_lt.mp ((le_max_right |a-L| |b-L|).trans_lt h)
  linarith only [ha.1, hb.2, hab]

/-- No common positive slope approximates all eight actual finite-window
densities more accurately than the factor 242/257. The second statement
attains the lower bound. -/
theorem real_window_minimax :
    (∀ x L : ℝ, 5/8 ≤ x → x ≤ 7/8 → 0 < L →
      ∃ i j : ℤ, -4 ≤ i ∧ i ≤ 3 ∧ -4 ≤ j ∧ j ≤ 3 ∧
        (242/257 : ℝ)*L ≤ max |windowDensity x i-L| |windowDensity x j-L|) ∧
    (∀ j : ℤ, -4 ≤ j → j ≤ 3 →
      |windowDensity (14/19) j - 65792/255255| ≤
        (242/257 : ℝ)*(65792/255255)) := by
  constructor
  · intro x L hx₁ hx₂ _hL
    have hcenter : (32672640 : ℝ) * x ≤ (centreIndex x : ℝ) :=
      Int.le_ceil _
    have hxlo : 40 * denominator ≤ centreIndex x := by
      change (20420400 : ℤ) ≤ centreIndex x
      have hloReal : (20420400 : ℝ) ≤ (centreIndex x : ℝ) := by linarith only [hx₁, hcenter]
      exact_mod_cast hloReal
    have hxhi : centreIndex x ≤ 56 * denominator := by
      change ⌈(32672640 : ℝ)*x⌉ ≤ (28588560 : ℤ)
      apply Int.ceil_le.mpr
      norm_num <;> linarith only [hx₂]
    obtain ⟨i,j,hi₁,hi₂,hj₁,hj₂,hcount⟩ := sharp_six.1 (centreIndex x) hxlo hxhi
    refine ⟨i,j,hi₁,hi₂,hj₁,hj₂, minimax_bound _ _ _ ?_⟩
    have counts : 499 * (binWeight (centreIndex x) i : ℝ) ≤
        15 * (binWeight (centreIndex x) j : ℝ) := by exact_mod_cast hcount
    unfold windowDensity
    linarith only [counts]
  · have hx : centreIndex (14/19) = 24074577 := by
      unfold centreIndex
      norm_num
    have weightAt (n : ℕ) := congrArg (fun xs : List ℕ => xs[n]?) sharp_six.2
    have w0 : binWeight 24074577 (-4 : ℤ) = 3992 := by simpa using weightAt 0
    have w1 : binWeight 24074577 (-3 : ℤ) = 120 := by simpa using weightAt 1
    have w2 : binWeight 24074577 (-2 : ℤ) = 128 := by simpa using weightAt 2
    have w3 : binWeight 24074577 (-1 : ℤ) = 2400 := by simpa using weightAt 3
    have w4 : binWeight 24074577 (0 : ℤ) = 2000 := by simpa using weightAt 4
    have w5 : binWeight 24074577 (1 : ℤ) = 1440 := by simpa using weightAt 5
    have w6 : binWeight 24074577 (2 : ℤ) = 1536 := by simpa using weightAt 6
    have w7 : binWeight 24074577 (3 : ℤ) = 1328 := by simpa using weightAt 7
    intro j hj₁ hj₂
    interval_cases j <;> simp only [windowDensity, hx, w0, w1, w2, w3, w4, w5, w6, w7] <;>
      norm_num

end MathFleet.W28.SharpSix

namespace MathFleet.W28.SharpSix

/-- The independent specification constructs the same seven-prime atom list. -/
private theorem atoms_agree : atoms = _root_.W28SharpSixExpected.atoms := by
  have update_eq : extend = _root_.W28SharpSixExpected.extend := rfl
  simp only [atoms, _root_.W28SharpSixExpected.atoms, update_eq]

private theorem denominator_agrees :
    denominator = _root_.W28SharpSixExpected.denominator := rfl

/-- Relate the two independent recursors without unfolding 128 concrete atoms
inside a comparison of types. -/
private theorem mass_agrees (lo hi : ℤ) (xs : List (ℤ × ℕ)) :
    intervalMass lo hi xs = _root_.W28SharpSixExpected.intervalMass lo hi xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [intervalMass, _root_.W28SharpSixExpected.intervalMass, ih]

private theorem bin_agrees : binWeight = _root_.W28SharpSixExpected.binWeight := by
  funext z j
  simp only [binWeight, _root_.W28SharpSixExpected.binWeight, mass_agrees,
    atoms_agree, denominator_agrees]

private theorem centre_agrees : centreIndex = _root_.W28SharpSixExpected.centreIndex := rfl

private theorem density_agrees : windowDensity = _root_.W28SharpSixExpected.density := by
  funext x j
  simp only [windowDensity, _root_.W28SharpSixExpected.density, bin_agrees, centre_agrees]

/-- The atom test, integer certificate and real minimax bound in the independently
specified coordinates. -/
theorem finite_window_certificate : _root_.W28Expected := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [centre_agrees, denominator_agrees] using real_atom_membership
  · simpa only [_root_.W28ExpectedInteger, bin_agrees, denominator_agrees] using sharp_six
  · simpa only [density_agrees] using real_window_minimax

end MathFleet.W28.SharpSix
