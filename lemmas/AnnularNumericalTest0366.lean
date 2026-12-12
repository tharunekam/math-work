import Mathlib
import lemmas.LocalHorizonAllowanceC022
import lemmas.WeightedSumsetLowerC022

/-!
Finite arithmetic for the actual annular collision test.

Session `sess-20261211-2239-0366`. The numerical assembly follows the
reviewed actual low and remote estimates, with original credit retained
for W96/W9061606, 3727, 6b31, e7c4, polarized-9c42, cca8, c022, 7759,
and l8f5. The actual-set module supplies the statistics used here. The
scalar theorem derives its allowance, positive quotient parameters, and
strict slack; it does not assume the desired numerical test. No isolation,
registered H2/root result, or publication conclusion is asserted.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AnnularNumericalTest0366

private theorem square_bins (D : ℕ) (hD : 0 < D) :
    WeightedSumsetLowerC022.binCount (2 * D ^ 2 - 1) D = 2 * D - 1 := by
  have hlinear : 1 ≤ 2 * D := by omega
  have hsquare : 1 ≤ 2 * D ^ 2 :=
    Nat.succ_le_of_lt (by positivity : 0 < 2 * D ^ 2)
  have e₁ := Nat.sub_add_cancel hlinear
  have e₂ := Nat.sub_add_cancel hsquare
  have multiplied := congrArg (fun x : ℕ => x * (D + 1)) e₁
  have numerator : 2 * D ^ 2 - 1 + D = (2 * D - 1) * (D + 1) := by
    nlinarith only [multiplied, e₂]
  unfold WeightedSumsetLowerC022.binCount
  rw [numerator]
  exact Nat.mul_div_left _ (Nat.succ_pos D)

private theorem square_bins_mul_le (D : ℕ) (hD : 0 < D) :
    WeightedSumsetLowerC022.binCount (2 * D ^ 2 - 1) D * D ≤ 2 * D ^ 2 := by
  rw [square_bins D hD]
  calc
    (2 * D - 1) * D ≤ (2 * D) * D :=
      Nat.mul_le_mul_right D (Nat.sub_le _ _)
    _ = 2 * D ^ 2 := by ring

private theorem allowance_square_le (D U s : ℕ) (hU : 0 < U) :
    (LocalHorizonAllowanceC022.allowance D U s) ^ 2 ≤
      25 * U * D ^ 2 * (s + 1) := by
  let F := LocalHorizonAllowanceC022.allowance D U s
  have quadratic : F ^ 2 ≤ D * F + 8 * D ^ 2 * U * (s + 1) :=
    (LocalHorizonAllowanceC022.allowance_iff
      (X := F) (D := D) (U := U) (s := s)).mp (le_refl F)
  have amgm : 2 * D * F ≤ D ^ 2 + F ^ 2 := two_mul_le_add_sq D F
  have hone : 1 ≤ U * (s + 1) :=
    Nat.succ_le_of_lt (Nat.mul_pos hU (Nat.succ_pos s))
  have base : D ^ 2 ≤ U * D ^ 2 * (s + 1) := by
    calc
      D ^ 2 = D ^ 2 * 1 := (Nat.mul_one _).symm
      _ ≤ D ^ 2 * (U * (s + 1)) := Nat.mul_le_mul_left _ hone
      _ = U * D ^ 2 * (s + 1) := by ring
  change F ^ 2 ≤ 25 * U * D ^ 2 * (s + 1)
  nlinarith only [quadratic, amgm, base]

private theorem four_pow_as_two (n : ℕ) : (4 : ℕ) ^ n = (2 : ℕ) ^ (2 * n) := by
  change ((2 : ℕ) ^ 2) ^ n = (2 : ℕ) ^ (2 * n)
  exact (pow_mul (2 : ℕ) 2 n).symm

private theorem two_pow_square (n : ℕ) : ((2 : ℕ) ^ n) ^ 2 = (4 : ℕ) ^ n := by
  calc
    ((2 : ℕ) ^ n) ^ 2 = (2 : ℕ) ^ (n * 2) := (pow_mul (2 : ℕ) n 2).symm
    _ = (2 : ℕ) ^ (2 * n) := congrArg (fun e : ℕ => (2 : ℕ) ^ e) (Nat.mul_comm n 2)
    _ = (4 : ℕ) ^ n := (four_pow_as_two n).symm

/-- The direct actual-set caps suffice for the diagonal and short-gap error.
The exponent margins absorb all four terms, including at t=0. -/
theorem aligned_error_bound (t N V M : ℕ)
    (hN : N ≤ 2 * (2 : ℕ) ^ (12 * t))
    (hV : V ≤ 2 * (2 : ℕ) ^ (10 * t))
    (hM : M ^ 2 ≤ (2 : ℕ) ^ (2 * t)) :
    let D := (2 : ℕ) ^ (8 * t)
    let H := (4 : ℕ) ^ (8 * t)
    WeightedSumsetLowerC022.binCount (2 * H - 1) D *
        ((N + 2 * D) * V + 2 * (N + D) * D * M ^ 2) ≤
      28 * D ^ 2 * H := by
  let D := (2 : ℕ) ^ (8 * t)
  let H := (4 : ℕ) ^ (8 * t)
  let Q := WeightedSumsetLowerC022.binCount (2 * H - 1) D
  change Q * ((N + 2 * D) * V + 2 * (N + D) * D * M ^ 2) ≤ 28 * D ^ 2 * H
  have hD : 0 < D := by dsimp [D]; positivity
  have hH : H = D ^ 2 := (two_pow_square (8 * t)).symm
  have hQeq : Q = 2 * D - 1 := by
    change WeightedSumsetLowerC022.binCount (2 * H - 1) D = 2 * D - 1
    rw [hH]
    exact square_bins D hD
  have hQ : Q ≤ 2 * D := by
    rw [hQeq]
    exact Nat.sub_le _ _
  have scale : D ^ 2 * H = (2 : ℕ) ^ (32 * t) := by
    calc
      D ^ 2 * H = H * H := congrArg (fun x : ℕ => x * H) hH.symm
      _ = (4 : ℕ) ^ (8 * t + 8 * t) := (pow_add (4 : ℕ) (8 * t) (8 * t)).symm
      _ = (2 : ℕ) ^ (2 * (8 * t + 8 * t)) := four_pow_as_two _
      _ = (2 : ℕ) ^ (32 * t) :=
        congrArg (fun e : ℕ => (2 : ℕ) ^ e) (by omega)
  have p30 : (2 : ℕ) ^ (30 * t) ≤ (2 : ℕ) ^ (32 * t) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have p26 : (2 : ℕ) ^ (26 * t) ≤ (2 : ℕ) ^ (32 * t) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have first : Q * N * V ≤ 8 * (D ^ 2 * H) := by
    calc
      Q * N * V ≤ (2 * D) * (2 * (2 : ℕ) ^ (12 * t)) *
          (2 * (2 : ℕ) ^ (10 * t)) := Nat.mul_le_mul (Nat.mul_le_mul hQ hN) hV
      _ = 8 * ((2 : ℕ) ^ (8 * t) * (2 : ℕ) ^ (12 * t) *
          (2 : ℕ) ^ (10 * t)) := by dsimp [D]; ring
      _ = 8 * (2 : ℕ) ^ (8 * t + 12 * t + 10 * t) := by rw [pow_add, pow_add]
      _ = 8 * (2 : ℕ) ^ (30 * t) := by rw [show 8 * t + 12 * t + 10 * t = 30 * t by omega]
      _ ≤ 8 * (2 : ℕ) ^ (32 * t) := Nat.mul_le_mul_left 8 p30
      _ = 8 * (D ^ 2 * H) := by rw [scale]
  have second : Q * (2 * D) * V ≤ 8 * (D ^ 2 * H) := by
    calc
      Q * (2 * D) * V ≤ (2 * D) * (2 * D) * (2 * (2 : ℕ) ^ (10 * t)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right (2 * D) hQ) hV
      _ = 8 * ((2 : ℕ) ^ (8 * t) * (2 : ℕ) ^ (8 * t) *
          (2 : ℕ) ^ (10 * t)) := by dsimp [D]; ring
      _ = 8 * (2 : ℕ) ^ (8 * t + 8 * t + 10 * t) := by rw [pow_add, pow_add]
      _ = 8 * (2 : ℕ) ^ (26 * t) := by rw [show 8 * t + 8 * t + 10 * t = 26 * t by omega]
      _ ≤ 8 * (2 : ℕ) ^ (32 * t) := Nat.mul_le_mul_left 8 p26
      _ = 8 * (D ^ 2 * H) := by rw [scale]
  have third : 2 * Q * N * D * M ^ 2 ≤ 8 * (D ^ 2 * H) := by
    calc
      2 * Q * N * D * M ^ 2 ≤
          2 * (2 * D) * (2 * (2 : ℕ) ^ (12 * t)) * D * (2 : ℕ) ^ (2 * t) :=
        Nat.mul_le_mul
          (Nat.mul_le_mul_right D (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hQ) hN)) hM
      _ = 8 * ((2 : ℕ) ^ (8 * t) * (2 : ℕ) ^ (12 * t) *
          (2 : ℕ) ^ (8 * t) * (2 : ℕ) ^ (2 * t)) := by dsimp [D]; ring
      _ = 8 * (2 : ℕ) ^ (8 * t + 12 * t + 8 * t + 2 * t) := by
        rw [pow_add, pow_add, pow_add]
      _ = 8 * (2 : ℕ) ^ (30 * t) := by
        rw [show 8 * t + 12 * t + 8 * t + 2 * t = 30 * t by omega]
      _ ≤ 8 * (2 : ℕ) ^ (32 * t) := Nat.mul_le_mul_left 8 p30
      _ = 8 * (D ^ 2 * H) := by rw [scale]
  have fourth : 2 * Q * D ^ 2 * M ^ 2 ≤ 4 * (D ^ 2 * H) := by
    calc
      2 * Q * D ^ 2 * M ^ 2 ≤ 2 * (2 * D) * D ^ 2 * (2 : ℕ) ^ (2 * t) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right (D ^ 2) (Nat.mul_le_mul_left 2 hQ)) hM
      _ = 4 * ((2 : ℕ) ^ (8 * t) * (2 : ℕ) ^ (8 * t) *
          (2 : ℕ) ^ (8 * t) * (2 : ℕ) ^ (2 * t)) := by dsimp [D]; ring
      _ = 4 * (2 : ℕ) ^ (8 * t + 8 * t + 8 * t + 2 * t) := by
        rw [pow_add, pow_add, pow_add]
      _ = 4 * (2 : ℕ) ^ (26 * t) := by
        rw [show 8 * t + 8 * t + 8 * t + 2 * t = 26 * t by omega]
      _ ≤ 4 * (2 : ℕ) ^ (32 * t) := Nat.mul_le_mul_left 4 p26
      _ = 4 * (D ^ 2 * H) := by rw [scale]
  calc
    Q * ((N + 2 * D) * V + 2 * (N + D) * D * M ^ 2) =
        Q * N * V + Q * (2 * D) * V + 2 * Q * N * D * M ^ 2 +
          2 * Q * D ^ 2 * M ^ 2 := by ring
    _ ≤ 8 * (D ^ 2 * H) + 8 * (D ^ 2 * H) + 8 * (D ^ 2 * H) +
        4 * (D ^ 2 * H) := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add first second) third) fourth
    _ = 28 * D ^ 2 * H := by ring

/-- Derived positive quotient parameters and a strict numerical certificate.
The actual-set assembly supplies the low/remote statistics and the error
bound; no numerical test, allowance bound, or positive mass is assumed. -/
theorem scalar_test (h D H B C U W V M N Z : ℕ)
    (hB : 0 < B) (hC : 0 < C) (hU : 0 < U) (hD : 0 < D)
    (hH : H = D ^ 2)
    (hhuge : 2 * (25600 * U * C * B ^ 2) ≤ h)
    (hlow : h * D ^ 2 ≤ C * W ^ 2)
    (hremote : H ≤ B * Z)
    (herror : WeightedSumsetLowerC022.binCount (2 * H - 1) D *
        ((N + 2 * D) * V + 2 * (N + D) * D * M ^ 2) ≤ 28 * D ^ 2 * H) :
    let T := 25600 * U * C * B ^ 2
    let s := h / (2 * T)
    let q := 512 * B * C
    let r := h / (q * U)
    let Q := WeightedSumsetLowerC022.binCount (2 * H - 1) D
    let F := LocalHorizonAllowanceC022.allowance D U s
    let L := Q *
      (q * ((N + 2 * D) * V + 2 * (N + D) * D * M ^ 2 + 4 * D * (W * F)) +
        16 * D * D ^ 2 * ((h + 1) + (q * U - 1) * (r - 1)))
    0 < s ∧ 0 < r ∧ 1 ≤ q * U ∧
      16 * L ≤ 11 * (q * (W ^ 2 * Z)) ∧ L < q * (W ^ 2 * Z) := by
  let T := 25600 * U * C * B ^ 2
  let s := h / (2 * T)
  let q := 512 * B * C
  let r := h / (q * U)
  let Q := WeightedSumsetLowerC022.binCount (2 * H - 1) D
  let F := LocalHorizonAllowanceC022.allowance D U s
  let θ := (h + 1) + (q * U - 1) * (r - 1)
  let L := Q *
    (q * ((N + 2 * D) * V + 2 * (N + D) * D * M ^ 2 + 4 * D * (W * F)) +
      16 * D * D ^ 2 * θ)
  let S := W ^ 2 * Z
  let E₀ := Q * ((N + 2 * D) * V + 2 * (N + D) * D * M ^ 2)
  let E₁ := Q * (4 * D * (W * F))
  let E₂ := 16 * Q * D * D ^ 2 * θ
  change 0 < s ∧ 0 < r ∧ 1 ≤ q * U ∧ 16 * L ≤ 11 * (q * S) ∧ L < q * S
  change 2 * T ≤ h at hhuge
  change E₀ ≤ 28 * D ^ 2 * H at herror
  have hT : 0 < T := by dsimp [T]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have hqU : 0 < q * U := Nat.mul_pos hq hU
  have hh : 0 < h := by omega
  have hs : 0 < s := Nat.div_pos hhuge (by positivity)
  have qU_le : q * U ≤ 2 * T := by
    calc
      q * U = 1 * (q * U) := (Nat.one_mul _).symm
      _ ≤ (100 * B) * (q * U) :=
        Nat.mul_le_mul_right (q * U) (by omega : 1 ≤ 100 * B)
      _ = 2 * T := by dsimp [q, T]; ring
  have hr : 0 < r := Nat.div_pos (qU_le.trans hhuge) hqU
  have hs_floor : (2 * T) * s ≤ h := by
    simpa only [s, Nat.mul_comm] using Nat.div_mul_le_self h (2 * T)
  have hTs : T * (s + 1) ≤ h := by
    nlinarith only [hs_floor, hhuge]
  have h112 : 112 * (B * C) ≤ h := by
    calc
      112 * (B * C) ≤ 512 * (B * C) :=
        Nat.mul_le_mul_right (B * C) (by decide : 112 ≤ 512)
      _ = q := by dsimp [q]; ring
      _ ≤ q * U := by simpa only [Nat.mul_one] using
        Nat.mul_le_mul_left q (show 1 ≤ U from Nat.succ_le_of_lt hU)
      _ ≤ 2 * T := qU_le
      _ ≤ h := hhuge
  have hQD : Q * D ≤ 2 * H := by
    change WeightedSumsetLowerC022.binCount (2 * H - 1) D * D ≤ 2 * H
    rw [hH]
    exact square_bins_mul_le D hD
  have hmain : h * D ^ 2 * H ≤ (B * C) * S := by
    calc
      h * D ^ 2 * H ≤ (C * W ^ 2) * (B * Z) := Nat.mul_le_mul hlow hremote
      _ = (B * C) * S := by dsimp [S]; ring
  have hsignal : 112 * D ^ 2 * H ≤ S := by
    apply Nat.le_of_mul_le_mul_left (c := B * C) _ (Nat.mul_pos hB hC)
    calc
      (B * C) * (112 * D ^ 2 * H) = (112 * (B * C)) * D ^ 2 * H := by ring
      _ ≤ h * D ^ 2 * H := Nat.mul_le_mul_right H (Nat.mul_le_mul_right (D ^ 2) h112)
      _ ≤ (B * C) * S := hmain
  have hE₀ : 4 * E₀ ≤ S := by
    calc
      4 * E₀ ≤ 4 * (28 * D ^ 2 * H) := Nat.mul_le_mul_left 4 herror
      _ = 112 * D ^ 2 * H := by ring
      _ ≤ S := hsignal
  have hF : F ^ 2 ≤ 25 * U * D ^ 2 * (s + 1) := allowance_square_le D U s hU
  have hFW : 32 * B * F ≤ W := by
    apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp
    apply Nat.le_of_mul_le_mul_left (c := C) _ hC
    calc
      C * (32 * B * F) ^ 2 = (C * (32 * B) ^ 2) * F ^ 2 := by ring
      _ ≤ (C * (32 * B) ^ 2) * (25 * U * D ^ 2 * (s + 1)) :=
        Nat.mul_le_mul_left _ hF
      _ = T * (s + 1) * D ^ 2 := by dsimp [T]; ring
      _ ≤ h * D ^ 2 := Nat.mul_le_mul_right (D ^ 2) hTs
      _ ≤ C * W ^ 2 := hlow
  have hE₁base : E₁ ≤ 8 * H * W * F := by
    calc
      E₁ = 4 * (Q * D) * (W * F) := by dsimp [E₁]; ring
      _ ≤ 4 * (2 * H) * (W * F) :=
        Nat.mul_le_mul_right (W * F) (Nat.mul_le_mul_left 4 hQD)
      _ = 8 * H * W * F := by ring
  have hclose : 32 * H * W * F ≤ S := by
    apply Nat.le_of_mul_le_mul_left (c := B) _ hB
    calc
      B * (32 * H * W * F) = (H * W) * (32 * B * F) := by ring
      _ ≤ (H * W) * W := Nat.mul_le_mul_left (H * W) hFW
      _ = H * W ^ 2 := by ring
      _ ≤ (B * Z) * W ^ 2 := Nat.mul_le_mul_right (W ^ 2) hremote
      _ = B * S := by dsimp [S]; ring
  have hE₁ : 4 * E₁ ≤ S := by
    calc
      4 * E₁ ≤ 4 * (8 * H * W * F) := Nat.mul_le_mul_left 4 hE₁base
      _ = 32 * H * W * F := by ring
      _ ≤ S := hclose
  have hr_floor : (q * U) * r ≤ h := by
    simpa only [r, Nat.mul_comm] using Nat.div_mul_le_self h (q * U)
  have htheta : θ ≤ 3 * h := by
    have hproduct : (q * U - 1) * (r - 1) ≤ (q * U) * r :=
      Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
    dsimp [θ]
    omega
  have hE₂base : E₂ ≤ 96 * h * D ^ 2 * H := by
    calc
      E₂ = 16 * (Q * D) * D ^ 2 * θ := by dsimp [E₂]; ring
      _ ≤ 16 * (2 * H) * D ^ 2 * (3 * h) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right (D ^ 2) (Nat.mul_le_mul_left 16 hQD)) htheta
      _ = 96 * h * D ^ 2 * H := by ring
  have hE₂ : 16 * E₂ ≤ 3 * (q * S) := by
    calc
      16 * E₂ ≤ 16 * (96 * h * D ^ 2 * H) := Nat.mul_le_mul_left 16 hE₂base
      _ = 1536 * (h * D ^ 2 * H) := by ring
      _ ≤ 1536 * ((B * C) * S) := Nat.mul_le_mul_left 1536 hmain
      _ = 3 * (q * S) := by dsimp [q]; ring
  have hL : L = q * E₀ + q * E₁ + E₂ := by
    dsimp [L, E₀, E₁, E₂]
    ring
  have hslack : 16 * L ≤ 11 * (q * S) := by
    calc
      16 * L = (4 * q) * (4 * E₀) + (4 * q) * (4 * E₁) + 16 * E₂ := by
        rw [hL]
        ring
      _ ≤ (4 * q) * S + (4 * q) * S + 3 * (q * S) :=
        Nat.add_le_add
          (Nat.add_le_add (Nat.mul_le_mul_left (4 * q) hE₀)
            (Nat.mul_le_mul_left (4 * q) hE₁)) hE₂
      _ = 11 * (q * S) := by ring
  have hDsq : 0 < D ^ 2 := pow_pos hD 2
  have hHpos : 0 < H := by rw [hH]; exact hDsq
  have hWsq : 0 < W ^ 2 := by
    by_contra hnot
    have hz : W ^ 2 = 0 := by omega
    have hpositive : 0 < h * D ^ 2 := Nat.mul_pos hh hDsq
    rw [hz, Nat.mul_zero] at hlow
    omega
  have hZ : 0 < Z := by
    by_contra hnot
    have hz : Z = 0 := by omega
    rw [hz, Nat.mul_zero] at hremote
    omega
  have hR : 0 < q * S := Nat.mul_pos hq (Nat.mul_pos hWsq hZ)
  have hstrict : L < q * S := by omega
  exact ⟨hs, hr, Nat.succ_le_of_lt hqU, hslack, hstrict⟩

end AnnularNumericalTest0366
