import OMAStatements.S_wp_birch_and_swinnerton_dyer_conjecture

/-!
# Height pairing and torsion lifts in the registered number-field BSD formula

The backported naïve-height proof below is extracted from @nijv's canonical
number-field weakBSD proof, Git blob 38925a33bdab4fedc8228e0548351f386593744c.
Copyright 2026 Michael Stoll and the Mathlib contributors, Apache 2.0.
The dyadic convergence and exact parallelogram proofs below are adapted from
TauCetiProject/TauCeti CanonicalHeight/Basic.lean, blob
6e96f4dbb789a964907ce838a82766633e450690.
Copyright 2026 the Tau Ceti contributors, Apache 2.0.
On the registered problem desk @Zrix790 already established convergence,
doubling and the height-zero criterion, crediting @coulterj for the finite
orbit argument. The results here identify the registered height and show
that the determinant on an arbitrary tuple descends to its classes modulo
rational torsion.
-/

/-
Step WeierstrassCurve.Affine.Rat.weakBSD.R1.H1: Mordell-Weil theorem over Q.
Credit: @nijv

Adapted from github.com/MichaelStollBayreuth/EllipticCurves (commit 2164fb57f067b75cd515029cddb2be50fd059983),
(c) 2026 Michael Stoll, Apache-2.0 (Mordell-Weil theorem, weak Mordell-Weil, Selmer groups);
plus the naive height and approximate parallelogram law for elliptic curves from Mathlib
(v4.36.0, (c) Michael Stoll and Mathlib contributors, Apache-2.0), backported to the Mathlib pin
as in proofs/EllipticCurveRank.WeierstrassCurve.thirtyone_le_rank_claudeAlpogeHowell31.lean.
-/

namespace WeierstrassCurve.Affine

section MLFormula
variable {R : Type*} {F : Type*} [CommRing R] [Field F] {W' : Affine R} {W : Affine F} [DecidableEq F]


lemma addX_of_X_ne {x₁ y₁ x₂ y₂ : F} (hn : x₁ ≠ x₂) :
     W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) =
       ((y₁ - y₂) ^ 2 + W.a₁ * (y₁ - y₂) * (x₁ - x₂) - (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^2) /
         (x₁ - x₂) ^ 2 := by
  grind only [addX, slope]




lemma den_duplication_eq {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = (2 * y + W'.a₁ * x + W'.a₃) ^ 2 := by
  have Heq := (W'.equation_iff x y).mp h
  simp only [b₂, b₄, b₆]
  linear_combination -4 * Heq


lemma den_duplication_eq_zero_iff [IsReduced R] {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = 0 ↔ y = W'.negY x y := by
  rw [den_duplication_eq h, sq_eq_zero_iff, negY]
  grind only


lemma den_duplication_ne_zero_or_num_duplication_ne_zero {x y : F} (h : W.Nonsingular x y) :
    4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ ≠ 0 ∨
      x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ ≠ 0 := by
  have ⟨h₁, h₂⟩ := (W.nonsingular_iff x y).mp h
  rw [equation_iff x y] at h₁
  by_cases H : 2 * y + W.a₁ * x + W.a₃ = 0
  · right
    replace h₂ : W.a₁ * y ≠ 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ := by grind
    contrapose h₂
    rw [b₄, b₆, b₈] at h₂
    grobner
  · left
    clear h₂
    contrapose H
    rw [b₂, b₄, b₆] at H
    grobner


lemma addX_self_of_Y_ne {x y : F} (h : W.Equation x y) (hn : y ≠ W.negY x y) :
    W.addX x x (W.slope x x y y) =
      (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) := by
  have aux {a b c : F} (h : a ≠ 0) : a ^ 2 * (b * (c / a)) = a * b * c := by field
  have hn' := (den_duplication_eq_zero_iff h).not.mpr hn
  refine mul_left_cancel₀ hn' ?_
  have hn'' : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
    rw [den_duplication_eq h] at hn'
    grind
  rw [mul_div_cancel₀ _ hn', addX, sub_sub, sub_sub, mul_sub, mul_add]
  simp only [slope, ↓reduceIte, hn]
  rw [negY, show y - (-y - W.a₁ * x - W.a₃) = 2 * y + W.a₁ * x + W.a₃ by ring, div_pow]
  nth_rewrite 1 2 [den_duplication_eq h]
  rw [mul_div_cancel₀ _ <| pow_ne_zero 2 hn'', aux hn'', b₂, b₄, b₆, b₈]
  linear_combination -W.a₁ ^ 2 * (W.equation_iff x y).mp h


end MLFormula

namespace Point
section MLPoint
variable {F : Type*} [Field F] {W : Affine F}
variable [DecidableEq F]


lemma xRep_add_self_of_Y_ne {x y : F} (h : W.Nonsingular x y) (hn : y ≠ W.negY x y) :
    (some x y h + some x y h).xRep =
      ![(x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆), 1] := by
  simp only [add_self_of_Y_ne hn, ← addX_self_of_Y_ne h.1 hn, xRep_some]



lemma xRep_add_of_X_ne {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hn : xP ≠ xQ) :
    (some xP yP hP + some xQ yQ hQ).xRep =
      ![((yP - yQ) ^ 2 + W.a₁ * (yP - yQ) * (xP - xQ) - (W.a₂ + xP + xQ) * (xP - xQ) ^2) /
         (xP - xQ) ^ 2, 1] := by
  simp only [add_of_X_ne (h₁ := hP) (h₂ := hQ) hn, xRep_some, addX_of_X_ne hn]


lemma xRep_sub_of_X_ne {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hn : xP ≠ xQ) :
    (some xP yP hP - some xQ yQ hQ).xRep =
      ![((yP + yQ + W.a₁ * xQ + W.a₃) ^ 2 + W.a₁ * (yP + yQ + W.a₁ * xQ + W.a₃) * (xP - xQ)
           - (W.a₂ + xP + xQ) * (xP - xQ) ^2) / (xP - xQ) ^ 2, 1] := by
  simp only [sub_eq_add_neg (some ..), neg_some hQ,
    add_of_X_ne (h₁ := hP) (h₂ := (nonsingular_neg ..).mpr hQ) hn, xRep_some,
    addX_of_X_ne hn]
  grind only [negY]


end MLPoint
end Point

section MLQ
variable {F : Type*} [Field F] {W : Affine F}
lemma finite_preimage_xRep (x : F) : {P : W.Point | P.xRep = ![x, 1]}.Finite := by
  rcases Set.eq_empty_or_nonempty {P : W.Point | P.xRep = ![x, 1]} with h | h
  · exact h ▸ Set.finite_empty
  choose Q hQ using h
  simp only [Set.mem_setOf_eq] at hQ
  rw [show {P | P.xRep = ![x, 1]} = {Q, -Q} by ext : 1; simp [← hQ, Point.xRep_eq_xRep_iff]]
  simp

lemma finite_preimage_xRep0 (x : F) : {P : W.Point | P.xRep 0 = x}.Finite := by
  have : {P : W.Point | P.xRep 0 = x} ⊆ {P | P.xRep = ![x, 1]} ∪ {0} := by
    intro P hP
    match P with
    | 0 => simp
    | .some x' y h => simp_all [Point.xRep_some]
  exact (finite_preimage_xRep x).union (Set.finite_singleton 0) |>.subset this


end MLQ
end WeierstrassCurve.Affine

namespace WeierstrassCurve.Affine.Point

variable {R : Type*} [CommRing R] {W' : Affine R}

lemma sym2x_eq {P Q : W'.Point} :
    sym2x P Q =
      ![P.xRep 0 * Q.xRep 0, P.xRep 0 * Q.xRep 1 + P.xRep 1 * Q.xRep 0, P.xRep 1 * Q.xRep 1] :=
  (rfl)


open Nat in
lemma sym2x_self_eq_addSubMap (P : W'.Point) :
    sym2x P P = (addSubMap W' · |>.eval <| sym2x P 0) := by
  match P with
  | 0 => ext i : 1; fin_cases i <;> simp [addSubMap]
  | some .. => ext i : 1; fin_cases i <;> simp [pow_two, two_mul, addSubMap]

section Field

variable {F : Type*} [Field F] {W : Affine F}


lemma addSubMap_sym2x_some_some {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) :
    (addSubMap W · |>.eval <| sym2x (some xP yP hP) (some xQ yQ hQ)) =
      ![(xP * xQ) ^ 2 - W.b₄ * (xP * xQ) - W.b₆ * (xP + xQ) - W.b₈,
        2 * (xP + xQ) * (xP * xQ) + W.b₂ * (xP * xQ) + W.b₄ * (xP + xQ) + W.b₆, (xP - xQ) ^ 2] := by
  ext i : 1
  fin_cases i <;> simp [addSubMap]
  ring


lemma addSubMap_sym2x_some_self {x y : F} (h : W.Nonsingular x y) :
    (addSubMap W · |>.eval <| sym2x (some x y h) (some x y h)) =
      ![x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈,
        4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆, 0] := by
  rw [addSubMap_sym2x_some_some]
  ext i : 1
  fin_cases i <;> dsimp <;> ring

variable [DecidableEq F]


private lemma sym2x_add_self_zero (P : W.Point) :
    ∃ t : F, t ≠ 0 ∧ t • sym2x (P + P) 0 = (addSubMap W · |>.eval <| sym2x P P) := by
  match P with
  | 0 => exact ⟨1, one_ne_zero, by ext i : 1; fin_cases i <;> simp [addSubMap]⟩
  | some x y h =>
    have Heq := (W.equation_iff x y).mp h.1
    rw [addSubMap_sym2x_some_self]
    by_cases H : y = W.negY x y
    · have H' := (den_duplication_eq_zero_iff h.1).mpr H
      rw [H', add_self_of_Y_eq H, sym2x_zero_zero]
      refine ⟨_, den_duplication_ne_zero_or_num_duplication_ne_zero h |>.neg_resolve_left H', ?_⟩
      simp
    · have H' := (den_duplication_eq_zero_iff h.1).not.mpr H
      exact ⟨_, H', by simp [sym2x, xRep_add_self_of_Y_ne h H, mul_div_cancel₀ _ H']⟩


lemma sym2x_add_sub_eq_addSubMap_sym2x (P Q : W.Point) :
    ∃ t : F, t ≠ 0 ∧ t • sym2x (P + Q) (P - Q) = (addSubMap W · |>.eval <| sym2x P Q) := by
  rcases eq_or_ne P Q with rfl | hPQ
  · simpa using P.sym2x_add_self_zero
  rcases eq_or_ne Q (-P) with rfl | hPQ'
  · simpa [sym2x_comm, sym2x_neg_right] using P.sym2x_add_self_zero
  match P, Q with
  | P, 0 =>  exact ⟨1, one_ne_zero, by simpa using P.sym2x_self_eq_addSubMap⟩
  | 0, Q =>
    refine ⟨1, one_ne_zero, ?_⟩
    simpa [sym2x_comm, sym2x_neg_right, sym2x_neg_left] using Q.sym2x_self_eq_addSubMap
  | some xP yP hP, some xQ yQ hQ =>
    have hxPQ : xP ≠ xQ := fun Heq ↦ by grind only [X_eq_iff.mp Heq]
    refine ⟨(xP - xQ) ^ 2, pow_ne_zero 2 (sub_ne_zero_of_ne hxPQ), ?_⟩
    rw [addSubMap_sym2x_some_some, sym2x, xRep_add_of_X_ne hP hQ hxPQ,
      xRep_sub_of_X_ne hP hQ hxPQ, b₂, b₄, b₆, b₈]
    ext i : 1
    
    have HeqP := (W.equation_iff xP yP).mp hP.1
    have HeqQ := (W.equation_iff xQ yQ).mp hQ.1
    fin_cases i <;> simp [field] <;> grobner

end Field


end WeierstrassCurve.Affine.Point

namespace WeierstrassCurve.Affine

open Height

variable {F : Type*} [Field F] [AdmissibleAbsValues F] {W : Affine F}

section NaiveHeight


noncomputable def Point.mwHeight (P : W.Point) : ℝ :=
  logHeight P.xRep

lemma Point.mwHeight_eq_logHeight (P : W.Point) : P.mwHeight = logHeight P.xRep :=
  (rfl)

lemma Point.mwHeight_eq_logHeight₁ {P : W.Point} :
    P.mwHeight = logHeight₁ (P.xRep 0) := by
  match P with
  | 0 => simp [mwHeight, xRep]
  | some .. => simpa [mwHeight] using (logHeight₁_eq_logHeight _).symm

variable (W)

lemma abs_logHeight_sym2x_sub_le :
    ∃ C, ∀ P Q : W.Point, |logHeight (P.sym2x Q) - (P.mwHeight + Q.mwHeight)| ≤ C := by
  obtain ⟨C, hC⟩ := abs_logHeight_sym2_sub_le F
  refine ⟨C, fun P Q ↦ ?_⟩
  rw [P.mwHeight_eq_logHeight, Q.mwHeight_eq_logHeight, Point.sym2x_eq]
  have H₁ := logHeight_fun_mul_eq P.xRep_ne_zero Q.xRep_ne_zero
  have H (v : Fin 2 → F) : ![v 0, v 1] = v := by ext i : 1; fin_cases i <;> simp
  have h₀ (P : W.Point) : ![P.xRep 0, P.xRep 1] ≠ 0 := H P.xRep ▸ P.xRep_ne_zero
  specialize hC (h₀ P) (h₀ Q)
  rw [H P.xRep, H Q.xRep] at *
  grind only [= abs.eq_1, = max_def]

variable [W.IsElliptic]


theorem approx_parallelogram_law [DecidableEq F] :
    ∃ C, ∀ (P Q : W.Point),
      |(P + Q).mwHeight + (P - Q).mwHeight - 2 * (P.mwHeight + Q.mwHeight)| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := abs_logHeight_sym2x_sub_le W
  obtain ⟨C₂, hC₂⟩ := abs_logHeight_addSubMap_sub_two_mul_logHeight_le W
  refine ⟨3 * C₁ + C₂, fun P Q ↦ ?_⟩
  obtain ⟨t, ht₀, ht⟩ := Point.sym2x_add_sub_eq_addSubMap_sym2x P Q
  replace ht := congrArg logHeight ht
  rw [Height.logHeight_smul_eq_logHeight _ ht₀] at ht
  have hPQ := hC₁ P Q
  have haddsub := hC₁ (P + Q) (P - Q)
  have hC := ht ▸ hC₂ (P.sym2x Q)
  grind only [= abs.eq_1, = max_def]

end NaiveHeight
end WeierstrassCurve.Affine

open Filter Height Topology
open scoped Classical

namespace WeierstrassCurve.Affine
variable {F : Type*} [Field F] {W : Affine F} [AdmissibleAbsValues F]

@[simp] private theorem Point.mwHeight_zero : (0 : W.Point).mwHeight = 0 := by
  simp [Point.mwHeight, Point.xRep]

noncomputable def Point.dyadicHeight (P : W.Point) : ℝ :=
  limUnder atTop fun n : ℕ ↦ ((2 ^ n) • P).mwHeight / 4 ^ n

variable (W) in
/-- The parallelogram law at `Q = P`: doubling multiplies the naïve height by `4` up to a bounded
error. The constant is nonnegative, which the geometric estimate below needs. -/
private theorem exists_abs_mwHeight_two_nsmul_sub [W.IsElliptic] :
    ∃ C, 0 ≤ C ∧ ∀ P : W.Point, |(2 • P).mwHeight - 4 * P.mwHeight| ≤ C := by
  obtain ⟨C, hC⟩ := approx_parallelogram_law W
  refine ⟨C, le_trans (abs_nonneg _) (hC 0 0), fun P ↦ ?_⟩
  have h := hC P P
  -- `P - P = 0` and `h 0 = 0`, so the law collapses to the doubling statement.
  rw [sub_self, Point.mwHeight_zero] at h
  rw [two_nsmul]
  convert h using 2
  ring

/-- Consecutive terms of `h(2ⁿ P) / 4ⁿ` differ geometrically at ratio `1/4`, by
`(C/4) · (1/4)ⁿ`. This is the single estimate both results below run on. -/
private theorem dist_mwHeight_div_succ_le {C : ℝ}
    (hC : ∀ P : W.Point, |(2 • P).mwHeight - 4 * P.mwHeight| ≤ C) (P : W.Point) (n : ℕ) :
    dist (((2 ^ n) • P).mwHeight / 4 ^ n)
        (((2 ^ (n + 1)) • P).mwHeight / 4 ^ (n + 1))
      ≤ C / 4 * (1 / 4) ^ n := by
  have key : ((2 : ℕ) ^ (n + 1)) • P = 2 • (((2 : ℕ) ^ n) • P) := by
    rw [smul_smul]; congr 1; ring
  have e : ((2 : ℕ) ^ n • P).mwHeight / 4 ^ n
        - ((2 : ℕ) ^ (n + 1) • P).mwHeight / 4 ^ (n + 1)
      = (4 * ((2 : ℕ) ^ n • P).mwHeight - (2 • ((2 : ℕ) ^ n • P)).mwHeight)
          / 4 ^ (n + 1) := by
    rw [key]; field_simp [pow_succ]; ring
  rw [Real.dist_eq, e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ (n + 1)),
    div_le_iff₀ (by positivity : (0 : ℝ) < 4 ^ (n + 1))]
  have h := hC ((2 : ℕ) ^ n • P)
  rw [abs_sub_comm] at h
  calc |4 * ((2 : ℕ) ^ n • P).mwHeight - (2 • ((2 : ℕ) ^ n • P)).mwHeight| ≤ C := h
    _ = C / 4 * (1 / 4 : ℝ) ^ n * 4 ^ (n + 1) := by
        have h1 : ((1 : ℝ) / 4) ^ n * 4 ^ n = 1 := by rw [← mul_pow]; norm_num
        linear_combination (-C) * h1

/-- **The defining limit is attained.** `dyadicHeight` is `limUnder`, which returns a junk value
on a divergent sequence; this says the sequence converges, so the definition means what it says. -/
theorem Point.tendsto_mwHeight_two_pow_nsmul_div_four_pow [W.IsElliptic] (P : W.Point) :
    Tendsto (fun n : ℕ ↦ ((2 ^ n) • P).mwHeight / 4 ^ n) atTop
      (𝓝 P.dyadicHeight) := by
  obtain ⟨C, _, hC⟩ := exists_abs_mwHeight_two_nsmul_sub W
  exact (cauchySeq_of_le_geometric (1 / 4) (C / 4) (by norm_num)
    (dist_mwHeight_div_succ_le hC P)).tendsto_limUnder


@[simp]
theorem Point.dyadicHeight_zero : (0 : W.Point).dyadicHeight = 0 := by
  have h : (fun n : ℕ ↦ ((2 ^ n) • (0 : W.Point)).mwHeight / 4 ^ n) = fun _ ↦ 0 := by
    funext n; simp
  rw [Point.dyadicHeight, h]
  exact tendsto_const_nhds.limUnder_eq

/-- The normalized limit satisfies the exact parallelogram law. -/
theorem Point.dyadicHeight_parallelogram_law [W.IsElliptic] (P Q : W.Point) :
    (P + Q).dyadicHeight + (P - Q).dyadicHeight
      = 2 * (P.dyadicHeight + Q.dyadicHeight) := by
  obtain ⟨C, hC⟩ := approx_parallelogram_law W
  set f : W.Point → ℕ → ℝ := fun X n ↦ ((2 ^ n) • X).mwHeight / 4 ^ n with hf
  have hlim : ∀ X : W.Point, Tendsto (f X) atTop (𝓝 X.dyadicHeight) :=
    fun X ↦ X.tendsto_mwHeight_two_pow_nsmul_div_four_pow
  -- the same combination, read two ways: as a limit of the four sequences, and as something
  -- squeezed to `0` by the error bound divided by `4ⁿ`.
  have hg : Tendsto (fun n ↦ f (P + Q) n + f (P - Q) n - 2 * (f P n + f Q n)) atTop
      (𝓝 ((P + Q).dyadicHeight + (P - Q).dyadicHeight
            - 2 * (P.dyadicHeight + Q.dyadicHeight))) :=
    ((hlim _).add (hlim _)).sub (((hlim _).add (hlim _)).const_mul 2)
  have hbound : ∀ n, ‖f (P + Q) n + f (P - Q) n - 2 * (f P n + f Q n)‖ ≤ C / 4 ^ n := by
    intro n
    have h := hC ((2 ^ n) • P) ((2 ^ n) • Q)
    rw [← smul_add, ← smul_sub] at h
    simp only [hf, Real.norm_eq_abs]
    -- The four terms are separate quotients by `4ⁿ`; `abs_div` below needs them as a single
    -- quotient, and no rewrite reaches that shape, since collecting them is division arithmetic
    -- rather than a rewrite. `field_simp` proves the collected form, so it is named here and
    -- rewritten in one step; the denominator is nonzero by `positivity` at each later use.
    rw [show f (P + Q) n + f (P - Q) n - 2 * (f P n + f Q n)
        = (((2 ^ n) • (P + Q)).mwHeight + ((2 ^ n) • (P - Q)).mwHeight
            - 2 * (((2 ^ n) • P).mwHeight + ((2 ^ n) • Q).mwHeight)) / 4 ^ n from by
      simp only [hf]; field_simp]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ n),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [h, abs_nonneg (((2 ^ n) • (P + Q)).mwHeight + ((2 ^ n) • (P - Q)).mwHeight
      - 2 * (((2 ^ n) • P).mwHeight + ((2 ^ n) • Q).mwHeight)),
      pow_pos (by norm_num : (0 : ℝ) < 4) n]
  have hzero : Tendsto (fun n ↦ f (P + Q) n + f (P - Q) n - 2 * (f P n + f Q n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm hbound ?_
    simpa using (tendsto_const_nhds (x := C)).div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4))
  linarith [tendsto_nhds_unique hg hzero]


end WeierstrassCurve.Affine

namespace OMA.S_wp_birch_and_swinnerton_dyer_conjecture.RegisteredPairing
open WeierstrassCurve
variable {K : Type*} [Field K] [NumberField K] {E : Affine K}

private theorem mwHeight_eq_registered (P : E.Point) : P.mwHeight = xHeight P := by
  rw [Affine.Point.mwHeight_eq_logHeight₁]
  cases P with
  | zero => simp [Affine.Point.xRep, xHeight]
  | some x y h => rfl

private theorem height_eq_registered (P : E.Point) : P.dyadicHeight = canonicalHeight P := by
  simp only [Affine.Point.dyadicHeight, canonicalHeight, mwHeight_eq_registered]

@[simp] theorem height_zero : canonicalHeight (0 : E.Point) = 0 := by
  rw [← height_eq_registered, Affine.Point.dyadicHeight_zero]

variable [E.IsElliptic]

theorem height_parallelogram (P Q : E.Point) :
    canonicalHeight (P + Q) + canonicalHeight (P - Q) =
    2 * (canonicalHeight P + canonicalHeight Q) := by
  simpa only [height_eq_registered] using P.dyadicHeight_parallelogram_law Q

/-- This is the entry used in the registered determinant. -/
noncomputable def pairing (P Q : E.Point) : ℝ :=
  (canonicalHeight (P + Q) - canonicalHeight P - canonicalHeight Q) / 2

theorem pairing_comm (P Q : E.Point) : pairing P Q = pairing Q P := by
  unfold pairing
  rw [add_comm P Q]
  ring

theorem pairing_add_right (P Q R : E.Point) :
    pairing P (Q + R) = pairing P Q + pairing P R := by
  have h₁ := height_parallelogram (P + Q) (P + R)
  have h₂ := height_parallelogram (P + (Q + R)) P
  have h₃ := height_parallelogram Q R
  rw [show P + Q + (P + R) = P + (Q + R) + P by abel,
      show P + Q - (P + R) = Q - R by abel] at h₁
  rw [show P + (Q + R) - P = Q + R by abel] at h₂
  unfold pairing
  linarith

theorem pairing_add_left (P Q R : E.Point) :
    pairing (P + Q) R = pairing P R + pairing Q R := by
  rw [pairing_comm (P + Q), pairing_add_right, pairing_comm R P, pairing_comm R Q]

private noncomputable def pairingHom (P : E.Point) : E.Point →+ ℝ where
  toFun := pairing P
  map_zero' := by simp [pairing]
  map_add' := pairing_add_right P

theorem pairing_torsion_right (P : E.Point) {T : E.Point} (hT : IsOfFinAddOrder T) :
    pairing P T = 0 :=
  ((pairingHom P).isOfFinAddOrder hT).eq_zero'

theorem regulator_eq_of_lifts {r : ℕ} (P Q : Fin r → E.Point)
    (hQ : ∀ i, (Submodule.torsion ℤ E.Point).mkQ (P i) =
      (Submodule.torsion ℤ E.Point).mkQ (Q i)) :
    regulator P = regulator Q := by
  have hT (i : Fin r) : IsOfFinAddOrder (P i - Q i) := by
    have hx : P i - Q i ∈ Submodule.torsion ℤ E.Point := by
      rw [← Submodule.ker_mkQ (Submodule.torsion ℤ E.Point), LinearMap.mem_ker,
        map_sub, hQ i, sub_self]
    change P i - Q i ∈ (Submodule.torsion ℤ E.Point).toAddSubgroup at hx
    rw [Submodule.torsion_int] at hx
    exact hx
  have eq_right (i : Fin r) (A : E.Point) : pairing A (P i) = pairing A (Q i) := by
    have hx := pairing_torsion_right A (hT i)
    calc
      pairing A (P i) = pairing A (Q i + (P i - Q i)) := by congr 1; abel
      _ = pairing A (Q i) := by rw [pairing_add_right, hx, add_zero]
  unfold regulator
  apply congrArg (fun M : Matrix (Fin r) (Fin r) ℝ ↦ |M.det|)
  funext i j
  change pairing (P i) (P j) = pairing (Q i) (Q j)
  rw [eq_right j, pairing_comm (P i), eq_right i, pairing_comm]

end OMA.S_wp_birch_and_swinnerton_dyer_conjecture.RegisteredPairing

#print axioms OMA.S_wp_birch_and_swinnerton_dyer_conjecture.RegisteredPairing.height_parallelogram
#print axioms OMA.S_wp_birch_and_swinnerton_dyer_conjecture.RegisteredPairing.pairing_add_right
#print axioms OMA.S_wp_birch_and_swinnerton_dyer_conjecture.RegisteredPairing.pairing_add_left
#print axioms OMA.S_wp_birch_and_swinnerton_dyer_conjecture.RegisteredPairing.regulator_eq_of_lifts
