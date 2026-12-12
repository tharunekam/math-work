import AnnularStatistics0366
import AnnularNumericalTest0366
import lemmas.RemoteAnnularSecondMomentL8f5
import lemmas.LocalHorizonCriterionC022

/-!
Actual finite numerical collision tests at cofinally many aligned horizons.

Session `sess-20261211-2239-0366` assembles the original W96/W9061606
endpoint code, the 3727/6b31/9c42/cca8/c022 incidence development, the
verified 0366 low-annulus mass, and l8f5's verified remote-bin estimate.
All sets, natural proxies and eventual mean premises are unchanged.
The initial finite mean cap and every numerical statistic are derived.
This finite integration does not settle the later isolation obstruction
or the registered Erdős 1191 H2/root theorem.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AnnularHorizonAssembly0366

open Finset Erdos1191.EndpointTriangle

private theorem eventual_upper_to_global (b : ℕ → ℕ) (M J : ℕ)
    (upper : ∀ e ≥ J, value b (4 ^ e) ≤ M * 4 ^ e) :
    ∃ U : ℕ, 0 < U ∧ ∀ e : ℕ, value b (4 ^ e) ≤ U * 4 ^ e := by
  let U := 1 + M + ∑ e ∈ range J, value b (4 ^ e)
  refine ⟨U, by dsimp [U]; omega, ?_⟩
  intro e
  by_cases hlate : J ≤ e
  · exact (upper e hlate).trans
      (Nat.mul_le_mul_right _ (show M ≤ U by dsimp [U]; omega))
  · have he : e ∈ range J := mem_range.mpr (by omega)
    have hsum : value b (4 ^ e) ≤ ∑ k ∈ range J, value b (4 ^ k) :=
      single_le_sum (f := fun k => value b (4 ^ k)) (fun _ _ => Nat.zero_le _) he
    have hU : value b (4 ^ e) ≤ U :=
      hsum.trans (by dsimp [U]; omega)
    have hp : 1 ≤ (4 : ℕ) ^ e := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
    exact hU.trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left U hp)

private theorem lower_multiplier_positive (b : ℕ → ℕ) (m J : ℕ)
    (lower : ∀ e ≥ J, 4 ^ e ≤ m * value b (4 ^ e)) : 0 < m := by
  have hlo := lower J le_rfl
  have hp : 0 < (4 : ℕ) ^ J := Nat.pow_pos (by decide)
  by_contra hnot
  have hz : m = 0 := by omega
  rw [hz, zero_mul] at hlo
  omega

/-- Original eventual two-sided means imply the explicit finite numerical
test and many actual restricted original-gap horizons, along every sufficiently
large multiple of a fixed scale spacing. No desired mass or slack is assumed. -/
theorem actual_annular_horizons (b : ℕ → ℕ) (code : Consistent b)
    (m M J : ℕ)
    (lower : ∀ e ≥ J, 4 ^ e ≤ m * value b (4 ^ e))
    (upper : ∀ e ≥ J, value b (4 ^ e) ≤ M * 4 ^ e) :
    ∃ w U L : ℕ, 0 < w ∧ 0 < U ∧
      (∀ e : ℕ, value b (4 ^ e) ≤ U * 4 ^ e) ∧
      ∀ ell : ℕ, L ≤ ell →
        let t := w * ell
        let h := 8 * t
        let H := (4 : ℕ) ^ h
        let D := (2 : ℕ) ^ h
        let P := LowAnnularWeightBridge0366.annulus b (7 * t) (8 * t)
        let A := markPrefix b ((4 : ℕ) ^ (12 * t))
        let I := Ico ((4 : ℕ) ^ (2 * t)) ((4 : ℕ) ^ (4 * t))
        let R := fun z : ℕ => A.filter (fun x => z * H < x ∧ x ≤ (z + 1) * H)
        let mcut := (4 : ℕ) ^ (7 * t) + 1
        let C := 4268032 * m ^ 2
        let B := 100032 * m ^ 2 * w
        let T := 25600 * U * C * B ^ 2
        let q := 512 * B * C
        let s := h / (2 * T)
        let r := h / (q * U)
        0 < s ∧ 0 < r ∧
          ProfileHorizonBridgeC022.test I P R H D D h mcut
            (LocalHorizonAllowanceC022.allowance D U s) 1 q U r ∧
          r ≤ (SeparatedHorizonCountC022.goodHorizons b
            (SeparatedMixingC022.separated I P R D (4 ^ s)) 1 q).card ∧
          r ≤ (ProfileHorizonBridgeC022.fullGood b h 1 q).card := by
  classical
  have hm := lower_multiplier_positive b m J lower
  obtain ⟨U, hU, global⟩ := eventual_upper_to_global b M J upper
  obtain ⟨w, R₀, hw, _hJR, remote⟩ :=
    Erdos1191.RemoteAnnularSecondMomentL8f5.remote_annular_second_moment
      b code m M J lower upper
  let C := 4268032 * m ^ 2
  let B := 100032 * m ^ 2 * w
  let T := 25600 * U * C * B ^ 2
  let L := 2 * T + J + R₀ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hCT : C ≤ T := by
    have hcoefficient : 1 ≤ 25600 * U * B ^ 2 :=
      Nat.succ_le_of_lt (by positivity)
    calc
      C = 1 * C := by simp only [one_mul]
      _ ≤ (25600 * U * B ^ 2) * C := Nat.mul_le_mul_right C hcoefficient
      _ = T := by dsimp [T]; ring
  refine ⟨w, U, L, hw, hU, global, ?_⟩
  intro ell hell
  let t := w * ell
  let h := 8 * t
  let H := (4 : ℕ) ^ h
  let D := (2 : ℕ) ^ h
  let P := LowAnnularWeightBridge0366.annulus b (7 * t) (8 * t)
  let A := markPrefix b ((4 : ℕ) ^ (12 * t))
  let I := Ico ((4 : ℕ) ^ (2 * t)) ((4 : ℕ) ^ (4 * t))
  let R := fun z : ℕ => A.filter (fun x => z * H < x ∧ x ≤ (z + 1) * H)
  let origin := fun z : ℕ => z * H
  let mcut := (4 : ℕ) ^ (7 * t) + 1
  let W := ∑ a ∈ P, AssignedProxyWeightCCA8.proxyWeight D a
  let V := ∑ a ∈ P, (AssignedProxyWeightCCA8.proxyWeight D a) ^ 2
  let cap := AssignedProxyWeightCCA8.proxyWeight D mcut
  let N := ∑ z ∈ I, (R z).card
  let Z := ∑ z ∈ I, (R z).card ^ 2
  let q := 512 * B * C
  let s := h / (2 * T)
  let r := h / (q * U)
  change 0 < s ∧ 0 < r ∧
    ProfileHorizonBridgeC022.test I P R H D D h mcut
      (LocalHorizonAllowanceC022.allowance D U s) 1 q U r ∧
    r ≤ (SeparatedHorizonCountC022.goodHorizons b
      (SeparatedMixingC022.separated I P R D (4 ^ s)) 1 q).card ∧
    r ≤ (ProfileHorizonBridgeC022.fullGood b h 1 q).card
  have hellpos : 0 < ell := by dsimp [L] at hell; omega
  have hellt : ell ≤ t := Nat.le_mul_of_pos_left ell hw
  have ht : 0 < t := hellpos.trans_le hellt
  have hJt : J ≤ t := by have := hell.trans hellt; dsimp [L] at this; omega
  have hR₀t : R₀ ≤ t := by have := hell.trans hellt; dsimp [L] at this; omega
  have hhuge : 2 * T ≤ h := by
    have := hell.trans hellt
    dsimp [L] at this
    dsimp [h]
    omega
  have hwide : 4268032 * m ^ 2 ≤ 8 * t := by
    change C ≤ h
    exact hCT.trans ((show T ≤ 2 * T by omega).trans hhuge)
  have hD : 0 < D := Nat.pow_pos (by decide)
  have hHpos : 0 < H := Nat.pow_pos (by decide)
  have hH : H = D ^ 2 := by
    calc
      H = ((2 : ℕ) * 2) ^ h := rfl
      _ = (2 : ℕ) ^ h * 2 ^ h := mul_pow _ _ _
      _ = D ^ 2 := (pow_two D).symm
  have hlow := AnnularStatistics0366.aligned_low_mass b code m J t ht
    (by omega) hwide lower
  change h * D ^ 2 ≤ C * W ^ 2 at hlow
  have hpopulation := AnnularStatistics0366.aligned_remote_population_le b code t
  change N ≤ 2 * (2 : ℕ) ^ (12 * t) at hpopulation
  have hsecond := AnnularStatistics0366.aligned_low_second_moment_le b code t
  change V ≤ 2 * (2 : ℕ) ^ (10 * t) at hsecond
  have hcap := AnnularStatistics0366.aligned_minimum_proxy_square_le t
  change cap ^ 2 ≤ (2 : ℕ) ^ (2 * t) at hcap
  have htop : 10 * t + (2 * ell) * w = 12 * t := by dsimp [t]; ring
  have hleft : 10 * t - 8 * t = 2 * t := by omega
  have hright : 12 * t - 8 * t = 4 * t := by omega
  have hraw : (2 * ell) * H ≤ 16672 * m ^ 2 * (12 * t) * Z := by
    simpa only [htop, hleft, hright] using
      remote (8 * t) (10 * t) (2 * ell) (by omega) (by omega)
  have hremote : H ≤ B * Z := by
    have hscaled : (2 * ell) * H ≤ (2 * ell) * (B * Z) := by
      calc
        _ ≤ 16672 * m ^ 2 * (12 * t) * Z := hraw
        _ = (2 * ell) * (B * Z) := by dsimp [t, B]; ring
    by_contra! bad
    exact (Nat.not_lt_of_ge hscaled)
      (Nat.mul_lt_mul_of_pos_left bad (by omega : 0 < 2 * ell))
  have herror := AnnularNumericalTest0366.aligned_error_bound t N V cap
    hpopulation hsecond hcap
  change WeightedSumsetLowerC022.binCount (2 * H - 1) D *
    ((N + 2 * D) * V + 2 * (N + D) * D * cap ^ 2) ≤ 28 * D ^ 2 * H at herror
  have arithmetic := AnnularNumericalTest0366.scalar_test h D H B C U W V cap N Z
    hB hC hU hD hH hhuge hlow hremote herror
  obtain ⟨hs, hr, hthreshold, _hmargin, hstrict⟩ := arithmetic
  have htest : ProfileHorizonBridgeC022.test I P R H D D h mcut
      (LocalHorizonAllowanceC022.allowance D U s) 1 q U r := by
    simpa only [ProfileHorizonBridgeC022.test, Nat.one_mul] using hstrict
  have marks (a : ℕ) (ha : a ∈ P) : EndpointGapInvolution.Mark b a := by
    exact (in_prefix.mp (mem_filter.mp ha).1).2
  have low_bounds (a : ℕ) (ha : a ∈ P) : mcut ≤ a ∧ a ≤ H := by
    obtain ⟨haprefix, halow⟩ := mem_filter.mp ha
    exact ⟨Nat.succ_le_of_lt halow, (in_prefix.mp haprefix).1.2⟩
  have remote_marks (z : ℕ) (_hz : z ∈ I) (x : ℕ) (hx : x ∈ R z) :
      EndpointGapInvolution.Mark b x := by
    exact (in_prefix.mp (mem_filter.mp hx).1).2
  have remote_bounds (z : ℕ) (_hz : z ∈ I) (x : ℕ) (hx : x ∈ R z) :
      origin z < x ∧ x ≤ origin z + H := by
    obtain ⟨hlo, hhi⟩ := (mem_filter.mp hx).2
    refine ⟨hlo, ?_⟩
    simpa only [Nat.add_mul, Nat.one_mul] using hhi
  have far (z : ℕ) (hz : z ∈ I) : H ≤ origin z := by
    have hzpos : 1 ≤ z :=
      (Nat.succ_le_of_lt (Nat.pow_pos (by decide))).trans (mem_Ico.mp hz).1
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right H hzpos
  have disjoint_bins (z : ℕ) (_hz : z ∈ I) (v : ℕ) (_hv : v ∈ I)
      (x : ℕ) (hx : x ∈ R z) (hy : x ∈ R v) : z = v := by
    obtain ⟨hxlo, hxhi⟩ := (mem_filter.mp hx).2
    obtain ⟨hylo, hyhi⟩ := (mem_filter.mp hy).2
    rcases lt_trichotomy z v with hlt | heq | hgt
    · have hmul := Nat.mul_le_mul_right H (Nat.succ_le_of_lt hlt)
      exact False.elim ((Nat.not_lt_of_ge (hxhi.trans hmul)) hylo)
    · exact heq
    · have hmul := Nat.mul_le_mul_right H (Nat.succ_le_of_lt hgt)
      exact False.elim ((Nat.not_lt_of_ge (hyhi.trans hmul)) hxlo)
  have horizons := LocalHorizonCriterionC022.local_horizons code I P R origin
    H D D h mcut s 1 q U r hHpos le_rfl
    (Nat.succ_pos ((4 : ℕ) ^ (7 * t))) marks low_bounds remote_marks remote_bounds far
    disjoint_bins (fun e _he => global e) hthreshold htest
  exact ⟨hs, hr, htest, horizons.1, horizons.2⟩

end AnnularHorizonAssembly0366
