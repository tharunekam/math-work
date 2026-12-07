import Mathlib

/-!
Character-modulated averages of arithmetic progressions over a prime field.
The real generalized von Neumann bound and its auxiliary lemmas below are from
@nnkostov's upstream PR #30065. The two-coordinate character absorption
argument is for the local two-colour counting step in @Katsurado's PR #110061.
-/

namespace OMA.Erdos138GvN

open Finset

private lemma equiv_addRight_apply {G : Type*} [AddGroup G] (a x : G) :
    Equiv.addRight a x = x + a := rfl

private lemma equiv_addLeft_apply {G : Type*} [AddGroup G] (a x : G) :
    Equiv.addLeft a x = a + x := rfl

private lemma equiv_mulLeft0_apply {F : Type*} [GroupWithZero F] (a : F) (ha : a ≠ 0) (x : F) :
    Equiv.mulLeft₀ a ha x = a * x := rfl

private lemma avg_sq_le {ι : Type*} [Fintype ι] (hcard : 0 < (Fintype.card ι : ℝ))
    (a : ι → ℝ) :
    ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, a i) ^ 2 ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (a i) ^ 2 := by
  set N : ℝ := (Fintype.card ι : ℝ)
  set μ : ℝ := N⁻¹ * ∑ i : ι, a i
  have hN : N ≠ 0 := hcard.ne'
  have hsum_a : ∑ i : ι, a i = N * μ := by
    dsimp only [μ]
    rw [← mul_assoc, mul_inv_cancel₀ hN, one_mul]
  have hvar : 0 ≤ ∑ i : ι, (a i - μ) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hexp : ∑ i : ι, (a i - μ) ^ 2 = (∑ i : ι, (a i) ^ 2) - N * μ ^ 2 := by
    have h1 : ∀ i : ι, (a i - μ) ^ 2 = (a i) ^ 2 - 2 * μ * a i + μ ^ 2 := fun i => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum_a]
    dsimp only [N]
    ring
  have hle : N * μ ^ 2 ≤ ∑ i : ι, (a i) ^ 2 := by linarith
  calc
    μ ^ 2 = N⁻¹ * (N * μ ^ 2) := by rw [← mul_assoc, inv_mul_cancel₀ hN, one_mul]
    _ ≤ N⁻¹ * ∑ i : ι, (a i) ^ 2 := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hcard.le)

private lemma avg_pow_two_le {ι : Type*} [Fintype ι] (hcard : 0 < (Fintype.card ι : ℝ)) :
    ∀ (n : ℕ) (a : ι → ℝ), (∀ i, 0 ≤ a i) →
      ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, a i) ^ (2 ^ n) ≤
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (a i) ^ (2 ^ n)
  | 0, _, _ => by simp
  | n + 1, a, ha => by
    have hnonneg : 0 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, a i :=
      mul_nonneg (inv_nonneg.mpr hcard.le) (Finset.sum_nonneg fun i _ => ha i)
    have ih := avg_pow_two_le hcard n a ha
    have hstep := pow_le_pow_left₀ (pow_nonneg hnonneg _) ih 2
    have hfin := hstep.trans (avg_sq_le hcard (fun i => (a i) ^ (2 ^ n)))
    simpa only [pow_succ, pow_mul] using hfin

private def piSuccEquiv {m : ℕ} (α : Type*) :
    (Fin (m + 1) → α) ≃ (Fin m → α) × α where
  toFun f := (fun i => f i.castSucc, f (Fin.last m))
  invFun p := Fin.snoc p.1 p.2
  left_inv f := by
    ext i
    refine Fin.lastCases ?_ ?_ i <;> simp
  right_inv p := by
    rcases p with ⟨f, x⟩
    apply Prod.ext
    · ext i; simp
    · simp

private lemma gowers_succ_eq {P : ℕ} [NeZero P] {m : ℕ} (u : ZMod P → ℝ) :
    ∑ h' : Fin (m + 1) → ZMod P, ∑ x : ZMod P,
        ∏ ω' : Fin (m + 1) → Bool,
          u (x + ∑ i : Fin (m + 1), if ω' i then h' i else 0) =
      ∑ h_last : ZMod P, ∑ x : ZMod P, ∑ h : Fin m → ZMod P,
        ∏ ω : Fin m → Bool,
          (u (x + ∑ i : Fin m, if ω i then h i else 0) *
            u ((x + ∑ i : Fin m, if ω i then h i else 0) + h_last)) := by
  rw [Fintype.sum_equiv (piSuccEquiv (ZMod P)) _
      (fun p => ∑ x : ZMod P, ∏ ω' : Fin (m + 1) → Bool,
        u (x + ∑ i : Fin (m + 1), if ω' i then Fin.snoc p.1 p.2 i else 0)) (fun h' => by
    have hs : Fin.snoc (piSuccEquiv (ZMod P) h').1 (piSuccEquiv (ZMod P) h').2 = h' :=
      (piSuccEquiv (ZMod P)).left_inv h'
    simp_rw [hs])]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun h_last _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Fintype.prod_equiv (piSuccEquiv Bool) _
      (fun p : (Fin m → Bool) × Bool => u (x + ∑ i : Fin (m + 1),
        if Fin.snoc (α := fun _ => Bool) p.1 p.2 i then
          Fin.snoc (α := fun _ => ZMod P) h h_last i
        else 0)) (fun ω' =>
    congrArg (fun φ : Fin (m + 1) → Bool =>
      u (x + ∑ i : Fin (m + 1),
        if φ i then Fin.snoc (α := fun _ => ZMod P) h h_last i else 0))
      ((piSuccEquiv Bool).left_inv ω').symm)]
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun ω _ => ?_
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fintype.prod_bool,
    if_true, Bool.false_eq_true, if_false, add_zero]
  rw [mul_comm, ← add_assoc]

private theorem gvN_general {P : ℕ} [NeZero P] [Fact P.Prime] :
    ∀ (n : ℕ) (u : ZMod P → ℝ)
      (g : Fin (n + 1) → ZMod P → ℝ), (∀ i z, |g i z| ≤ 1) →
      ∀ (c : Fin (n + 1) → ZMod P), (∀ i, c i ≠ 0) →
        |((P : ℝ) ^ 2)⁻¹ * ∑ y : ZMod P, ∑ r : ZMod P,
            u y * ∏ i : Fin (n + 1), g i (y + c i * r)| ^ (2 ^ (n + 1)) ≤
          ((P : ℝ) ^ (n + 2))⁻¹ * ∑ x : ZMod P, ∑ h : Fin (n + 1) → ZMod P,
            ∏ ω : Fin (n + 1) → Bool,
              u (x + ∑ i : Fin (n + 1), if ω i then h i else 0)
  | 0, u, g, hg, c, hc => by
    have hP_pos : 0 < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
    have hP_nonneg : 0 ≤ (P : ℝ) := hP_pos.le
    have hP_ne : (P : ℝ) ≠ 0 := hP_pos.ne'
    have hinner : ∀ y : ZMod P,
        ∑ r : ZMod P, u y * ∏ i : Fin 1, g i (y + c i * r) = u y * ∑ z : ZMod P, g 0 z := by
      intro y
      simp_rw [Fin.prod_univ_one, ← Finset.mul_sum]
      congr 1
      exact Fintype.sum_equiv ((Equiv.mulLeft₀ (c 0) (hc 0)).trans (Equiv.addLeft y))
        (fun r => g 0 (y + c 0 * r)) (g 0) fun _ => rfl
    have hfact : ((P : ℝ) ^ 2)⁻¹ * ∑ y : ZMod P, ∑ r : ZMod P,
          u y * ∏ i : Fin 1, g i (y + c i * r) =
        ((P : ℝ)⁻¹ * ∑ y : ZMod P, u y) * ((P : ℝ)⁻¹ * ∑ z : ZMod P, g 0 z) := by
      simp_rw [hinner, ← Finset.sum_mul]
      ring
    have hg_avg : |(P : ℝ)⁻¹ * ∑ z : ZMod P, g 0 z| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hP_nonneg)]
      calc
        (P : ℝ)⁻¹ * |∑ z : ZMod P, g 0 z|
          ≤ (P : ℝ)⁻¹ * ∑ z : ZMod P, |g 0 z| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hP_nonneg)
        _ ≤ (P : ℝ)⁻¹ * ∑ _z : ZMod P, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hg 0 z)
              (inv_nonneg.mpr hP_nonneg)
        _ = (P : ℝ)⁻¹ * (P : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card P, nsmul_eq_mul, mul_one]
        _ = 1 := inv_mul_cancel₀ hP_ne
    have hle : |((P : ℝ) ^ 2)⁻¹ * ∑ y : ZMod P, ∑ r : ZMod P,
          u y * ∏ i : Fin 1, g i (y + c i * r)| ≤
        |(P : ℝ)⁻¹ * ∑ y : ZMod P, u y| := by
      rw [hfact, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hg_avg
    have hsq : |((P : ℝ) ^ 2)⁻¹ * ∑ y : ZMod P, ∑ r : ZMod P,
          u y * ∏ i : Fin 1, g i (y + c i * r)| ^ (2 ^ 1) ≤
        ((P : ℝ)⁻¹ * ∑ y : ZMod P, u y) ^ 2 := by
      simpa only [pow_one, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2
    refine hsq.trans_eq ?_
    have hrhs : ∑ x : ZMod P, ∑ h : Fin 1 → ZMod P,
          ∏ ω : Fin 1 → Bool, u (x + ∑ i : Fin 1, if ω i then h i else 0) =
        ∑ x : ZMod P, ∑ y : ZMod P, u x * u y := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod P)) _
          (fun h0 => ∏ ω : Fin 1 → Bool, u (x + ∑ i : Fin 1, if ω i then h0 else 0)) (fun h => by
        simp only [Fin.sum_univ_one]; rfl)]
      refine Fintype.sum_equiv (Equiv.addLeft x) _ (fun y => u x * u y) fun h0 => ?_
      rw [Fintype.prod_equiv (Equiv.funUnique (Fin 1) Bool) _
          (fun b => u (x + ∑ _i : Fin 1, if b then h0 else 0)) (fun ω => by
        simp only [Fin.sum_univ_one]; rfl)]
      rw [equiv_addLeft_apply]
      simp only [Fin.sum_univ_one, Fintype.prod_bool, if_true, Bool.false_eq_true, if_false,
        add_zero]
      rw [mul_comm]
    rw [hrhs, ← Finset.sum_mul_sum]
    ring
  | n + 1, u, g, hg, c, hc => by
    have hP_pos : 0 < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
    have hP_nonneg : 0 ≤ (P : ℝ) := hP_pos.le
    have hcard : 0 < (Fintype.card (ZMod P) : ℝ) := by rwa [ZMod.card P]
    let cL : ZMod P := c (Fin.last (n + 1))
    have hcL : cL ≠ 0 := hc (Fin.last (n + 1))
    let gL : ZMod P → ℝ := g (Fin.last (n + 1))
    let G (z r : ZMod P) : ℝ :=
      u (z - cL * r) * ∏ i : Fin (n + 1), g i.castSucc (z + (c i.castSucc - cL) * r)
    let A (z : ZMod P) : ℝ := (P : ℝ)⁻¹ * ∑ r : ZMod P, G z r
    let S : ℝ :=
      ((P : ℝ) ^ 2)⁻¹ * ∑ y : ZMod P, ∑ r : ZMod P,
        u y * ∏ i : Fin (n + 2), g i (y + c i * r)
    have hre : ∀ r : ZMod P,
        ∑ y : ZMod P, u y * ∏ i : Fin (n + 2), g i (y + c i * r) =
          ∑ z : ZMod P, gL z * G z r := by
      intro r
      refine Fintype.sum_equiv (Equiv.addRight (cL * r)) _ _ fun y => ?_
      rw [equiv_addRight_apply, Fin.prod_univ_castSucc]
      have hsub : (y + cL * r) - cL * r = y := add_sub_cancel_right y (cL * r)
      have hprod : ∏ i : Fin (n + 1), g i.castSucc (y + c i.castSucc * r) =
          ∏ i : Fin (n + 1), g i.castSucc ((y + cL * r) + (c i.castSucc - cL) * r) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        congr 1; ring
      have hlast : g (Fin.last (n + 1)) (y + c (Fin.last (n + 1)) * r) = gL (y + cL * r) := rfl
      dsimp only [G]
      rw [hsub, ← hprod, hlast]
      ring
    have hS_eq : S = (P : ℝ)⁻¹ * ∑ z : ZMod P, gL z * A z := by
      dsimp only [S, A]
      rw [Finset.sum_comm]
      simp_rw [hre]
      rw [Finset.sum_comm]
      have hpull : ∀ z : ZMod P, gL z * ((P : ℝ)⁻¹ * ∑ r : ZMod P, G z r) =
          (P : ℝ)⁻¹ * (gL z * ∑ r : ZMod P, G z r) := fun z => by ring
      simp_rw [hpull, ← Finset.mul_sum, ← mul_assoc]
      congr 1
      ring
    have hS_abs : |S| ≤ (P : ℝ)⁻¹ * ∑ z : ZMod P, |A z| := by
      rw [hS_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hP_nonneg)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hP_nonneg)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hg (Fin.last (n + 1)) z)
    have havg : ((P : ℝ)⁻¹ * ∑ z : ZMod P, |A z|) ^ 2 ≤ (P : ℝ)⁻¹ * ∑ z : ZMod P, (A z) ^ 2 := by
      have h0 := avg_sq_le hcard (fun z => |A z|)
      simpa only [ZMod.card P, sq_abs] using h0
    have hS_sq : |S| ^ 2 ≤ (P : ℝ)⁻¹ * ∑ z : ZMod P, (A z) ^ 2 :=
      (pow_le_pow_left₀ (abs_nonneg S) hS_abs 2).trans havg
    let ut (t y : ZMod P) : ℝ := u y * u (y + (-cL * t))
    let gt (t : ZMod P) (i : Fin (n + 1)) (w : ZMod P) : ℝ :=
      g i.castSucc w * g i.castSucc (w + (c i.castSucc - cL) * t)
    let Xt (t : ZMod P) : ℝ :=
      ((P : ℝ) ^ 2)⁻¹ * ∑ y : ZMod P, ∑ r : ZMod P,
        ut t y * ∏ i : Fin (n + 1), gt t i (y + c i.castSucc * r)
    have hAz_sq : ∀ z : ZMod P,
        (A z) ^ 2 = ((P : ℝ) ^ 2)⁻¹ * ∑ r : ZMod P, ∑ t : ZMod P, G z r * G z (r + t) := by
      intro z
      dsimp only [A]
      rw [mul_pow, ← inv_pow]
      congr 1
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      exact (Fintype.sum_equiv (Equiv.addLeft r)
        (fun t => G z r * G z (r + t)) (fun r' => G z r * G z r') fun _ => rfl).symm
    have hsum_eq : (P : ℝ)⁻¹ * ∑ z : ZMod P, (A z) ^ 2 = (P : ℝ)⁻¹ * ∑ t : ZMod P, Xt t := by
      congr 1
      have hpull : ∑ z : ZMod P, (A z) ^ 2 =
          ((P : ℝ) ^ 2)⁻¹ * ∑ z : ZMod P, ∑ r : ZMod P, ∑ t : ZMod P, G z r * G z (r + t) := by
        simp only [hAz_sq]
        rw [← Finset.mul_sum]
      have hmid : ∀ t : ZMod P,
          ∑ z : ZMod P, ∑ r : ZMod P, G z r * G z (r + t) =
            ∑ y : ZMod P, ∑ r : ZMod P,
              ut t y * ∏ i : Fin (n + 1), gt t i (y + c i.castSucc * r) := by
        intro t
        rw [Finset.sum_comm]
        rw [Finset.sum_comm (f := fun y r => ut t y * ∏ i : Fin (n + 1), gt t i (y + c i.castSucc * r))]
        refine Finset.sum_congr rfl fun r _ => ?_
        refine (Fintype.sum_equiv (Equiv.addRight (cL * r))
          (fun y => ut t y * ∏ i : Fin (n + 1), gt t i (y + c i.castSucc * r))
          (fun z => G z r * G z (r + t)) fun y => ?_).symm
        rw [equiv_addRight_apply]
        dsimp only [G, ut, gt]
        rw [Finset.prod_mul_distrib]
        have hu1 : (y + cL * r) - cL * r = y := add_sub_cancel_right y (cL * r)
        have hu2 : (y + cL * r) - cL * (r + t) = y + (-cL * t) := by ring
        have hp1 : ∏ i : Fin (n + 1), g i.castSucc ((y + cL * r) + (c i.castSucc - cL) * r) =
            ∏ i : Fin (n + 1), g i.castSucc (y + c i.castSucc * r) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          congr 1; ring
        have hp2 :
            ∏ i : Fin (n + 1), g i.castSucc ((y + cL * r) + (c i.castSucc - cL) * (r + t)) =
              ∏ i : Fin (n + 1),
                g i.castSucc ((y + c i.castSucc * r) + (c i.castSucc - cL) * t) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          congr 1; ring
        rw [hu1, hu2, hp1, hp2]
        ring
      have hcomm :
          ∑ z : ZMod P, ∑ r : ZMod P, ∑ t : ZMod P, G z r * G z (r + t) =
            ∑ t : ZMod P, ∑ z : ZMod P, ∑ r : ZMod P, G z r * G z (r + t) := by
        simp_rw [Finset.sum_comm (s := Finset.univ) (f := fun r t => G _ r * G _ (r + t))]
        exact Finset.sum_comm
      rw [hpull, hcomm]
      simp_rw [hmid]
      dsimp only [Xt]
      rw [Finset.mul_sum]
    have hS_sq' : |S| ^ 2 ≤ (P : ℝ)⁻¹ * ∑ t : ZMod P, Xt t := hS_sq.trans_eq hsum_eq
    have hS_abs_sum : |S| ^ 2 ≤ (P : ℝ)⁻¹ * ∑ t : ZMod P, |Xt t| := by
      refine hS_sq'.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hP_nonneg))
      exact Finset.sum_le_sum fun t _ => le_abs_self (Xt t)
    have hpow_lift : |S| ^ (2 ^ (n + 2)) ≤ ((P : ℝ)⁻¹ * ∑ t : ZMod P, |Xt t|) ^ (2 ^ (n + 1)) := by
      rw [pow_succ', pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg |S|) hS_abs_sum (2 ^ (n + 1))
    have hjensen :
        ((P : ℝ)⁻¹ * ∑ t : ZMod P, |Xt t|) ^ (2 ^ (n + 1)) ≤
          (P : ℝ)⁻¹ * ∑ t : ZMod P, |Xt t| ^ (2 ^ (n + 1)) := by
      have h0 := avg_pow_two_le hcard (n + 1) (fun t => |Xt t|) (fun t => abs_nonneg _)
      simpa only [ZMod.card P] using h0
    have hih :
        (P : ℝ)⁻¹ * ∑ t : ZMod P, |Xt t| ^ (2 ^ (n + 1)) ≤
          (P : ℝ)⁻¹ * ∑ t : ZMod P,
            ((P : ℝ) ^ (n + 2))⁻¹ * ∑ x : ZMod P, ∑ h : Fin (n + 1) → ZMod P,
              ∏ ω : Fin (n + 1) → Bool,
                ut t (x + ∑ i : Fin (n + 1), if ω i then h i else 0) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) (inv_nonneg.mpr hP_nonneg)
      have hgt : ∀ i z, |gt t i z| ≤ 1 := fun i z => by
        dsimp only [gt]
        rw [abs_mul]
        exact mul_le_one₀ (hg i.castSucc z) (abs_nonneg _) (hg i.castSucc _)
      have hc' : ∀ i : Fin (n + 1), c i.castSucc ≠ 0 := fun i => hc i.castSucc
      exact gvN_general n (ut t) (gt t) hgt (fun i => c i.castSucc) hc'
    refine (hpow_lift.trans hjensen).trans (hih.trans_eq ?_)
    rw [← Finset.mul_sum, ← mul_assoc, show (P : ℝ)⁻¹ * ((P : ℝ) ^ (n + 2))⁻¹ =
        ((P : ℝ) ^ (n + 3))⁻¹ by rw [pow_succ, mul_inv]; ring]
    congr 1
    dsimp only [ut]
    rw [Fintype.sum_equiv (Equiv.mulLeft₀ (-cL) (neg_ne_zero.mpr hcL)) _
        (fun h_last => ∑ x : ZMod P, ∑ h : Fin (n + 1) → ZMod P,
          ∏ ω : Fin (n + 1) → Bool,
            u (x + ∑ i : Fin (n + 1), if ω i then h i else 0) *
              u ((x + ∑ i : Fin (n + 1), if ω i then h i else 0) + h_last))
        (fun _ => by simp only [equiv_mulLeft0_apply])]
    rw [← gowers_succ_eq u, Finset.sum_comm]

end OMA.Erdos138GvN

namespace E138.Modulated

open Finset

variable {p : ℕ} [NeZero p]

noncomputable def meanR (f : ZMod p → ZMod p → ℝ) : ℝ :=
  ((p : ℝ) ^ 2)⁻¹ * ∑ y, ∑ r, f y r

noncomputable def meanC (f : ZMod p → ZMod p → ℂ) : ℂ :=
  ((((p : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * ∑ y, ∑ r, f y r

noncomputable def profile {n : ℕ} (c : Fin n → ZMod p) (u : ZMod p → ℝ)
    (g : Fin n → ZMod p → ℝ) (y r : ZMod p) : ℝ :=
  u y * ∏ i : Fin n, g i (y + c i * r)

noncomputable def cube (s : ℕ) (u : ZMod p → ℝ) : ℝ :=
  ((p : ℝ) ^ (s + 1))⁻¹ * ∑ x : ZMod p, ∑ h : Fin s → ZMod p,
    ∏ ω : Fin s → Bool, u (x + ∑ i : Fin s, if ω i then h i else 0)

/-- The centered coordinate can carry an arbitrary real function. -/
theorem test_bound [Fact p.Prime] {s : ℕ} (hs : 1 ≤ s)
    (c : Fin s → ZMod p) (hc : ∀ i, c i ≠ 0) (u : ZMod p → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (hu : cube s u < ε ^ (2 ^ s))
    (g : Fin s → ZMod p → ℝ) (hg : ∀ i z, |g i z| ≤ 1) :
    |meanR (profile c u g)| ≤ ε := by
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  have hraw := @OMA.Erdos138GvN.gvN_general p _ _ n u g hg c hc
  have hr : |meanR (profile c u g)| ^ (2 ^ (n + 1)) ≤ cube (n + 1) u := by
    simpa [meanR, profile, cube, Nat.add_assoc] using hraw
  by_contra! h
  exact (not_lt_of_ge (pow_le_pow_left₀ hε h.le (2 ^ (n + 1)))) (hr.trans_lt hu)

private lemma meanC_re (f : ZMod p → ZMod p → ℂ) :
    (meanC f).re = meanR (fun y r => (f y r).re) := by
  simp only [meanC, meanR, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.re_sum]

private lemma meanC_im (f : ZMod p → ZMod p → ℂ) :
    (meanC f).im = meanR (fun y r => (f y r).im) := by
  simp only [meanC, meanR, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, Complex.im_sum]

private lemma meanR_add (f g : ZMod p → ZMod p → ℝ) :
    meanR (fun y r => f y r + g y r) = meanR f + meanR g := by
  simp [meanR, Finset.sum_add_distrib, mul_add]

private lemma meanR_sub (f g : ZMod p → ZMod p → ℝ) :
    meanR (fun y r => f y r - g y r) = meanR f - meanR g := by
  simp [meanR, Finset.sum_sub_distrib, mul_sub]

private lemma with_two_tests {s : ℕ} (c : Fin s → ZMod p) (u : ZMod p → ℝ)
    (g : Fin s → ZMod p → ℝ) (hg : ∀ i z, |g i z| ≤ 1)
    (i j : Fin s) (v w : ZMod p → ℝ) (hv : ∀ z, |v z| ≤ 1) (hw : ∀ z, |w z| ≤ 1)
    {ε : ℝ} (test : ∀ h : Fin s → ZMod p → ℝ, (∀ t z, |h t z| ≤ 1) →
      |meanR (profile c u h)| ≤ ε) :
    |meanR (fun y r => profile c u g y r * v (y + c i * r) * w (y + c j * r))| ≤ ε := by
  classical
  let h (t : Fin s) (z : ZMod p) : ℝ :=
    g t z * (if t = i then v z else 1) * (if t = j then w z else 1)
  have hh : ∀ t z, |h t z| ≤ 1 := by
    intro t z
    have hv' : |if t = i then v z else (1 : ℝ)| ≤ 1 := by split_ifs <;> simp_all
    have hw' : |if t = j then w z else (1 : ℝ)| ≤ 1 := by split_ifs <;> simp_all
    simp only [h, abs_mul]
    calc
      _ ≤ (1 * 1 : ℝ) * 1 :=
        mul_le_mul (mul_le_mul (hg t z) hv' (abs_nonneg _) zero_le_one)
          hw' (abs_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have heq : profile c u h = fun y r =>
      profile c u g y r * v (y + c i * r) * w (y + c j * r) := by
    funext y r
    simp only [profile, h, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
    ring
  rw [← heq]
  exact test h hh

/-- A character in the start and step factors through two nonparallel coordinates. -/
theorem split_phase [Fact p.Prime] (a b c d : ZMod p) (hcd : c ≠ d) :
    ∃ α β : ZMod p, ∀ y r : ZMod p,
      ZMod.stdAddChar (a*y+b*r) =
        ZMod.stdAddChar (α*(y+c*r)) * ZMod.stdAddChar (β*(y+d*r)) := by
  let α := (b - a*d)/(c-d)
  let β := a-α
  have he : α * (c - d) = b - a*d := div_mul_cancel₀ _ (sub_ne_zero.mpr hcd)
  have he' : α*c+β*d = b := by
    dsimp [β]
    linear_combination he
  refine ⟨α, β, fun y r => ?_⟩
  rw [← AddChar.map_add_eq_mul]
  congr 1
  calc
    a*y+b*r = a*y+(α*c+β*d)*r := by rw [he']
    _ = α*(y+c*r)+β*(y+d*r) := by dsimp [β]; ring

/-- A single Fourier mode on the start and step costs at most four real tests.
The distinguished coordinate carrying the balanced function remains untouched. -/
theorem modulated_bound [Fact p.Prime] {s : ℕ} (hs : 1 ≤ s)
    (c : Fin s → ZMod p) (hc : ∀ i, c i ≠ 0) (u : ZMod p → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (hu : cube s u < ε ^ (2 ^ s))
    (g : Fin s → ZMod p → ℝ) (hg : ∀ i z, |g i z| ≤ 1)
    (i j : Fin s) (hij : c i ≠ c j) (a b : ZMod p) :
    ‖meanC (fun y r => ZMod.stdAddChar (a*y+b*r) * (profile c u g y r : ℂ))‖ ≤ 4*ε := by
  classical
  obtain ⟨α, β, hab⟩ := split_phase a b (c i) (c j) hij
  let χ (f z : ZMod p) := ZMod.stdAddChar (f*z)
  let R (f z : ZMod p) := (χ f z).re
  let I (f z : ZMod p) := (χ f z).im
  have hn (f z : ZMod p) : ‖χ f z‖ = 1 := by
    dsimp [χ]
    exact (ZMod.stdAddChar (N := p)).norm_apply _
  have hR (f z : ZMod p) : |R f z| ≤ 1 := (Complex.abs_re_le_norm _).trans (hn f z).le
  have hI (f z : ZMod p) : |I f z| ≤ 1 := (Complex.abs_im_le_norm _).trans (hn f z).le
  let K (v w : ZMod p → ℝ) (y r : ZMod p) :=
    profile c u g y r * v (y+c i*r) * w (y+c j*r)
  have hK (v w : ZMod p → ℝ) (hv : ∀ z, |v z| ≤ 1) (hw : ∀ z, |w z| ≤ 1) :
      |meanR (K v w)| ≤ ε :=
    with_two_tests c u g hg i j v w hv hw (test_bound hs c hc u hε hu)
  let Z (y r : ZMod p) : ℂ := ZMod.stdAddChar (a*y+b*r) * (profile c u g y r : ℂ)
  have er : (fun y r => (Z y r).re) =
      fun y r => K (R α) (R β) y r - K (I α) (I β) y r := by
    funext y r
    simp only [Z, hab, K, R, I, χ, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    ring
  have ei : (fun y r => (Z y r).im) =
      fun y r => K (R α) (I β) y r + K (I α) (R β) y r := by
    funext y r
    simp only [Z, hab, K, R, I, χ, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_add]
    ring
  have br : |(meanC Z).re| ≤ 2*ε := by
    rw [meanC_re, er, meanR_sub]
    calc
      _ ≤ |meanR (K (R α) (R β))| + |meanR (K (I α) (I β))| := by
        simpa only [sub_eq_add_neg, abs_neg] using
          abs_add_le (meanR (K (R α) (R β))) (-meanR (K (I α) (I β)))
      _ ≤ 2*ε := by linarith [hK (R α) (R β) (hR α) (hR β), hK (I α) (I β) (hI α) (hI β)]
  have bi : |(meanC Z).im| ≤ 2*ε := by
    rw [meanC_im, ei, meanR_add]
    calc
      _ ≤ |meanR (K (R α) (I β))| + |meanR (K (I α) (R β))| := abs_add_le _ _
      _ ≤ 2*ε := by linarith [hK (R α) (I β) (hR α) (hI β), hK (I α) (R β) (hI α) (hR β)]
  exact (Complex.norm_le_abs_re_add_abs_im (meanC Z)).trans (by linarith)

/-- Start-variable form for an arbitrary surviving set of other progression
coordinates. The telescope may erase one or two elements of the original set. -/
theorem support_bound [Fact p.Prime] {k : ℕ} (hkp : k ≤ p) (i : Fin k)
    (S : Finset (Fin k)) (hi : i ∉ S) (hs : 2 ≤ S.card)
    (u : ZMod p → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (hu : cube S.card u < ε ^ (2 ^ S.card))
    (g : Fin k → ZMod p → ℝ) (hg : ∀ j ∈ S, ∀ z, |g j z| ≤ 1) (a b : ZMod p) :
    ‖meanC (fun x r => ZMod.stdAddChar (a*x+b*r) *
        ((u (x+(i.val : ZMod p)*r) * ∏ j ∈ S, g j (x+(j.val : ZMod p)*r) : ℝ) : ℂ))‖ ≤
      4*ε := by
  classical
  let l (j : Fin k) : ZMod p := j.val
  have hinj : Function.Injective l := by
    intro j t heq
    apply Fin.ext
    have h := congrArg ZMod.val heq
    simpa only [l, ZMod.val_natCast_of_lt (lt_of_lt_of_le j.isLt hkp),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le t.isLt hkp)] using h
  let e : Fin S.card ≃ S := S.equivFin.symm
  let c (t : Fin S.card) : ZMod p := l (e t).val - l i
  let G (t : Fin S.card) := g (e t).val
  have hc (t : Fin S.card) : c t ≠ 0 := by
    intro hz
    have h : (e t).val = i := hinj (sub_eq_zero.mp hz)
    exact hi (h ▸ (e t).property)
  let t₀ : Fin S.card := ⟨0, by omega⟩
  let t₁ : Fin S.card := ⟨1, by omega⟩
  have hneq : c t₀ ≠ c t₁ := by
    intro heq
    have h : l (e t₀).val = l (e t₁).val := by
      simpa only [c, sub_add_cancel] using congrArg (fun z => z + l i) heq
    have h' : t₀ = t₁ := e.injective (Subtype.ext (hinj h))
    have := congrArg Fin.val h'
    change 0 = 1 at this
    omega
  have enumerate (f : Fin k → ℝ) : (∏ t : Fin S.card, f (e t).val) = ∏ j ∈ S, f j := by
    calc
      _ = ∏ j : S, f j.val := Fintype.prod_equiv e _ _ fun t => rfl
      _ = _ := by rw [← Finset.attach_eq_univ, Finset.prod_attach]
  let T (x r : ZMod p) : ℂ :=
    ZMod.stdAddChar (a*x+b*r) *
      ((u (x+l i*r) * ∏ j ∈ S, g j (x+l j*r) : ℝ) : ℂ)
  let D (y r : ZMod p) : ℂ :=
    ZMod.stdAddChar (a*y+(b-a*l i)*r) * (profile c u G y r : ℂ)
  have shift (x r : ZMod p) : T x r = D (x+l i*r) r := by
    have hv : a*(x+l i*r)+(b-a*l i)*r = a*x+b*r := by ring
    have hp (t : Fin S.card) : x+l i*r+c t*r = x+l (e t).val*r := by
      dsimp [c]
      ring
    simp only [T, D, hv, profile, hp, G]
    rw [enumerate (fun j => g j (x+l j*r))]
  have hmean : meanC T = meanC D := by
    unfold meanC
    congr 1
    rw [Finset.sum_comm (f := T), Finset.sum_comm (f := D)]
    apply Finset.sum_congr rfl
    intro r _
    exact Fintype.sum_equiv (Equiv.addRight (l i*r)) _ _ fun x => shift x r
  change ‖meanC T‖ ≤ _
  rw [hmean]
  exact modulated_bound (by omega) c hc u hε hu G
    (fun t => hg (e t).val (e t).property) t₀ t₁ hneq a (b-a*l i)

end E138.Modulated
