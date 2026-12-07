import Mathlib

/-!
The order-two inverse inequality is due to @Williamnowak; the quantitative Roth density
increment to @kaceymon. The decomposition into parallelograms adapts the canonical
reduction by @M2gabyte (PR #35860). The Boolean-to-subset conversion also occurs in
the counting proof of the sibling H1.
-/

open Finset
open scoped BigOperators Classical

namespace E138Regularity

def FourierInverse : Prop :=
  ∀ (P : ℕ) [NeZero P] (g : ZMod P → ℝ), (∀ x, |g x| ≤ 1) → ∀ σ : ℝ,
    σ ≤ (𝔼 x, 𝔼 v, 𝔼 u, g x * g (x+v) * g (x+u) * g (x+v+u)) →
    ∃ ξ : ZMod P, σ ≤ ‖ZMod.dft (fun x => (g x : ℂ)) ξ / (P : ℂ)‖ ^ 2

/-- A single large Fourier coefficient of an interval-balanced indicator yields a
long ordinary progression with increased density. This is the linear case of the
inverse argument. Its scale and gain are explicit and independent of the degree. -/
def LinearIncrement : Prop :=
  ∀ (N P : ℕ) [NeZero P] (η : ℝ), 0 < N → 2*N < P → 0 < η → η ≤ 1/64 →
    (64/η)^8 ≤ (N : ℝ) → ∀ A : Finset ℕ, A ⊆ Icc 1 N →
    let δ : ℝ := (A.card : ℝ) / N
    let f (x : ZMod P) : ℝ := (if x.val ∈ A then 1 else 0) - δ * (if x.val ∈ Icc 1 N then 1 else 0)
    (∃ ξ : ZMod P, 4*η ≤ ‖ZMod.dft (fun x => (f x : ℂ)) ξ / (P : ℂ)‖) →
    ∃ a d M : ℕ, 1 ≤ d ∧ 1 ≤ M ∧ (N : ℝ)^η ≤ (M : ℝ) ∧
      (∀ i ∈ Icc 1 M, a + i*d ∈ Icc 1 N) ∧
      (δ+η)*(M : ℝ) ≤ (((Icc 1 M).filter fun i => a+i*d ∈ A).card : ℝ)


end E138Regularity

namespace OMA.E138F

open Finset ComplexConjugate

variable {P : ℕ} [NeZero P]

lemma orth (b : ZMod P) :
    ∑ x : ZMod P, ZMod.stdAddChar (N := P) (x * b) = if b = 0 then (P : ℂ) else 0 := by
  classical
  have h := AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar P)
  rw [h]
  split_ifs <;> simp [ZMod.card]

lemma inner (v w : ZMod P) (a b : ℂ) :
    ∑ ξ : ZMod P, a * ZMod.stdAddChar (N := P) (v * ξ) *
      (b * conj (ZMod.stdAddChar (N := P) (w * ξ))) = if v = w then a * b * P else 0 := by
  have h : ∀ ξ : ZMod P, a * ZMod.stdAddChar (N := P) (v * ξ) *
      (b * conj (ZMod.stdAddChar (N := P) (w * ξ))) =
      a * b * ZMod.stdAddChar (N := P) (ξ * (v - w)) := by
    intro ξ
    rw [← AddChar.map_neg_eq_conj, show ξ * (v - w) = v * ξ + -(w * ξ) by ring,
      AddChar.map_add_eq_mul]
    ring
  simp_rw [h, ← mul_sum, orth, sub_eq_zero]
  split_ifs <;> simp

/-- Parseval for the standard characters of `ZMod P`. -/
lemma parseval (h : ZMod P → ℂ) :
    ∑ ξ : ZMod P, ‖∑ v, h v * ZMod.stdAddChar (N := P) (v * ξ)‖ ^ 2 = P * ∑ v, ‖h v‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj', map_sum, map_mul, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  simp_rw [inner, sum_ite_eq, mem_univ, if_true]
  ring

/-- The squared modulus of a Fourier coefficient is the transform of the autocorrelation. -/
lemma dft_normsq (g : ZMod P → ℝ) (ξ : ZMod P) :
    ((‖ZMod.dft (fun x => (g x : ℂ)) ξ‖ ^ 2 : ℝ) : ℂ) =
      ∑ v, ((∑ a, g a * g (a + v) : ℝ) : ℂ) * ZMod.stdAddChar (N := P) (v * ξ) := by
  push_cast
  rw [← Complex.mul_conj', ZMod.dft_apply]
  simp_rw [smul_eq_mul, map_sum, map_mul, Complex.conj_ofReal, sum_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  refine (Equiv.sum_comp (Equiv.addLeft a) _).symm.trans ?_
  refine sum_congr rfl fun v _ => ?_
  simp only [Equiv.coe_addLeft]
  rw [← AddChar.map_neg_eq_conj, neg_neg, show v * ξ = -(a * ξ) + (a + v) * ξ by ring,
    AddChar.map_add_eq_mul]
  ring

theorem main (g : ZMod P → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    ∃ ξ : ZMod P, (∑ x, ∑ v, ∑ u, g x * g (x + v) * g (x + u) * g (x + v + u)) / (P : ℝ) ^ 3 ≤
      ‖ZMod.dft (fun x => (g x : ℂ)) ξ / (P : ℂ)‖ ^ 2 := by
  have hP : (0 : ℝ) < P := Nat.cast_pos.2 (NeZero.pos P)
  -- the autocorrelation form of the triple sum
  have hQ : (∑ x, ∑ v, ∑ u, g x * g (x + v) * g (x + u) * g (x + v + u)) =
      ∑ v, (∑ a, g a * g (a + v)) ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [sq, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, ← Equiv.sum_comp (Equiv.addLeft x) (fun y => g x * g (x + v) * (g y * g (y + v)))]
    refine sum_congr rfl fun u _ => ?_
    simp only [Equiv.coe_addLeft]
    rw [show x + v + u = x + u + v by ring]
    ring
  -- fourth moment
  have h4 : ∑ ξ : ZMod P, (‖ZMod.dft (fun x => (g x : ℂ)) ξ‖ ^ 2) ^ 2 =
      P * ∑ v, (∑ a, g a * g (a + v)) ^ 2 := by
    have := parseval (P := P) fun v => ((∑ a, g a * g (a + v) : ℝ) : ℂ)
    simp_rw [← dft_normsq g, Complex.norm_real, Real.norm_eq_abs, sq_abs] at this
    exact this
  -- second moment
  have h2 : ∑ ξ : ZMod P, ‖ZMod.dft (fun x => (g x : ℂ)) ξ‖ ^ 2 ≤ P * P := by
    have hF : ∀ ξ : ZMod P, ZMod.dft (fun x => (g x : ℂ)) ξ =
        ∑ v, (g v : ℂ) * ZMod.stdAddChar (N := P) (v * -ξ) := by
      intro ξ
      rw [ZMod.dft_apply]
      refine sum_congr rfl fun j _ => ?_
      rw [smul_eq_mul, mul_comm, mul_neg]
    simp_rw [hF]
    have hneg := Equiv.sum_comp (Equiv.neg (ZMod P))
      (fun ξ => ‖∑ v, (g v : ℂ) * ZMod.stdAddChar (N := P) (v * ξ)‖ ^ 2)
    simp only [Equiv.neg_apply] at hneg
    rw [hneg, parseval]
    refine mul_le_mul_of_nonneg_left ?_ hP.le
    calc ∑ v : ZMod P, ‖(g v : ℂ)‖ ^ 2 ≤ ∑ _v : ZMod P, (1 : ℝ) := by
          refine sum_le_sum fun v _ => ?_
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact pow_le_one₀ (abs_nonneg _) (hg v)
      _ = P := by simp [ZMod.card]
  obtain ⟨ξ₀, -, hmax⟩ := exists_max_image univ
    (fun ξ : ZMod P => ‖ZMod.dft (fun x => (g x : ℂ)) ξ‖ ^ 2) univ_nonempty
  refine ⟨ξ₀, ?_⟩
  have h3 : ∑ ξ : ZMod P, (‖ZMod.dft (fun x => (g x : ℂ)) ξ‖ ^ 2) ^ 2 ≤
      ‖ZMod.dft (fun x => (g x : ℂ)) ξ₀‖ ^ 2 * (P * P) := by
    calc ∑ ξ : ZMod P, (‖ZMod.dft (fun x => (g x : ℂ)) ξ‖ ^ 2) ^ 2
        ≤ ∑ ξ : ZMod P, ‖ZMod.dft (fun x => (g x : ℂ)) ξ₀‖ ^ 2 *
            ‖ZMod.dft (fun x => (g x : ℂ)) ξ‖ ^ 2 := by
          refine sum_le_sum fun ξ _ => ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hmax ξ (mem_univ ξ)) (sq_nonneg _)
      _ = ‖ZMod.dft (fun x => (g x : ℂ)) ξ₀‖ ^ 2 *
            ∑ ξ : ZMod P, ‖ZMod.dft (fun x => (g x : ℂ)) ξ‖ ^ 2 := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  rw [h4, ← hQ] at h3
  rw [norm_div, Complex.norm_natCast, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have h5 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (P : ℝ))
  nlinarith [h5, hP]

end OMA.E138F

theorem E138Regularity.fourier_inverse : E138Regularity.FourierInverse := by
  intro P _ g hg σ hσ
  obtain ⟨ξ, hξ⟩ := OMA.E138F.main g hg
  refine ⟨ξ, hσ.trans (le_trans (le_of_eq ?_) hξ)⟩
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, ZMod.card, ← Finset.sum_div]
  rw [div_div, div_div]
  congr 1
  ring

namespace OMA.Erdos138H2Roth

open Real

/-- Translating a window of integers: the shifted window covers the support. -/
lemma shift_sum {β : Type*} [AddCommMonoid β] (H : ℤ → β) (N : ℕ) (L c : ℤ)
    (hc1 : 1 ≤ c) (hcL : c ≤ L) (hH : ∀ y, y ∉ Icc (1:ℤ) N → H y = 0) :
    ∑ a ∈ Ico (-L) (N:ℤ), H (a + c) = ∑ y ∈ Icc (1:ℤ) N, H y := by
  have h1 : ∑ a ∈ Ico (-L) (N:ℤ), H (a + c) = ∑ y ∈ Ico (-L + c) (N + c), H y := by
    rw [← map_add_right_Ico, sum_map]; rfl
  rw [h1]
  symm
  apply sum_subset
  · intro y hy; simp only [mem_Icc, mem_Ico] at *; omega
  · intro y _ hy; exact hH y hy

lemma sum_zmod_val (P : ℕ) [NeZero P] {β : Type*} [AddCommMonoid β] (h : ℕ → β) :
    ∑ x : ZMod P, h x.val = ∑ y ∈ range P, h y := by
  rcases P with _ | n
  · exact absurd rfl (NeZero.ne 0)
  · exact Fin.sum_univ_eq_sum_range h (n+1)

lemma range_to_Icc {β : Type*} [AddCommMonoid β] (K : ℤ → β) (N P : ℕ) (hNP : N < P)
    (hK : ∀ y, y ∉ Icc (1:ℤ) N → K y = 0) :
    ∑ y ∈ range P, K (y : ℤ) = ∑ y ∈ Icc (1:ℤ) N, K y := by
  have : ∑ y ∈ range P, K (y : ℤ) = ∑ y ∈ (range P).map Nat.castEmbedding, K y := by
    rw [sum_map]; rfl
  rw [this]
  symm
  apply sum_subset
  · intro y hy
    simp only [mem_Icc] at hy
    simp only [mem_map, mem_range, Nat.castEmbedding_apply]
    exact ⟨y.toNat, by omega, by omega⟩
  · intro y _ hy; exact hK y hy

theorem roth_increment : E138Regularity.LinearIncrement := by
  intro N P _ η hN hP hη hη64 hNη A hA δ f hxi
  obtain ⟨ξ, hξ⟩ := hxi
  -- basic real facts
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0:ℝ) < N := by linarith
  have hAcard : (A.card : ℝ) ≤ N := by
    have := card_le_card hA; simp at this; exact_mod_cast this
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := by
    show (A.card : ℝ) / N ≤ 1
    rw [div_le_one hNpos]; exact hAcard
  have hδN : δ * N = A.card := by
    show (A.card : ℝ) / N * N = A.card
    field_simp
  -- the integer-indexed balanced function
  set A' : Finset ℤ := A.map Nat.castEmbedding with hA'
  have hA'sub : ∀ y ∈ A', y ∈ Icc (1:ℤ) N := by
    intro y hy
    simp only [hA', mem_map, Nat.castEmbedding_apply] at hy
    obtain ⟨n, hn, rfl⟩ := hy
    have := hA hn
    simp only [mem_Icc] at this ⊢
    omega
  let G : ℤ → ℝ := fun y => (if y ∈ A' then 1 else 0) - δ * (if y ∈ Icc (1:ℤ) N then 1 else 0)
  have hGsupp : ∀ y, y ∉ Icc (1:ℤ) N → G y = 0 := by
    intro y hy
    have : y ∉ A' := fun h => hy (hA'sub y h)
    simp only [G, if_neg this, if_neg hy]; ring
  have hGabs : ∀ y, |G y| ≤ 1 := by
    intro y
    by_cases h1 : y ∈ A'
    · have h2 := hA'sub y h1
      simp only [G, h1, h2, if_true]
      rw [abs_le]; constructor <;> linarith
    · simp only [G, h1, if_false]
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hGle : ∀ y, G y ≤ 1 := fun y => (abs_le.mp (hGabs y)).2
  have hGsum : ∑ y ∈ Icc (1:ℤ) N, G y = 0 := by
    simp only [G, sum_sub_distrib, ← mul_sum, sum_boole]
    have e1 : (Icc (1:ℤ) N).filter (fun y => y ∈ A') = A' := by
      ext y; simp only [mem_filter]; constructor
      · exact fun h => h.2
      · exact fun h => ⟨hA'sub y h, h⟩
    have e2 : (Icc (1:ℤ) N).filter (fun y => y ∈ Icc (1:ℤ) N) = Icc (1:ℤ) N := by
      ext y; simp
    rw [e1, e2, Int.card_Icc, hA', card_map]
    simp only [add_sub_cancel_right, Int.toNat_natCast]
    linarith
  -- phases
  set α : ℝ := (ξ.val : ℝ) / P with hα
  let θ : ℤ → ℝ := fun y => -(2 * π * ((y : ℝ) * α))
  let E : ℤ → ℂ := fun y => Complex.exp (Complex.I * (θ y : ℂ))
  have hEnorm : ∀ y, ‖E y‖ = 1 := fun y => Complex.norm_exp_I_mul_ofReal _
  have hEadd : ∀ a b, E (a + b) = E a * E b := by
    intro a b
    simp only [E, θ, ← Complex.exp_add]
    congr 1
    push_cast; ring
  -- the Fourier coefficient as an integer sum
  set F : ℂ := ∑ y ∈ Icc (1:ℤ) N, (G y : ℂ) * E y with hF
  have hP0 : 0 < P := by omega
  have hPpos : (0:ℝ) < P := by exact_mod_cast hP0
  have hdft : ZMod.dft (fun x => (f x : ℂ)) ξ = F := by
    rw [ZMod.dft_apply]
    have hterm : ∀ x : ZMod P, ZMod.stdAddChar (-(x * ξ)) • (f x : ℂ) =
        (G (x.val : ℤ) : ℂ) * E (x.val : ℤ) := by
      intro x
      have hfx : f x = G (x.val : ℤ) := by
        have i1 : (x.val ∈ A) ↔ ((x.val : ℤ) ∈ A') := by
          simp only [hA', mem_map, Nat.castEmbedding_apply, Nat.cast_inj, exists_eq_right]
        have i2 : (x.val ∈ Icc 1 N) ↔ ((x.val : ℤ) ∈ Icc (1:ℤ) N) := by
          simp only [mem_Icc]; omega
        simp only [f, G]
        rw [if_congr i1 rfl rfl, if_congr i2 rfl rfl]
      have hch : (ZMod.stdAddChar (-(x * ξ)) : ℂ) = E (x.val : ℤ) := by
        have hc : -(x * ξ) = (((-((x.val : ℤ) * (ξ.val : ℤ))) : ℤ) : ZMod P) := by
          push_cast
          simp
        rw [ZMod.stdAddChar_apply, hc, ZMod.toCircle_intCast]
        simp only [E, θ, hα]
        congr 1
        have : (P : ℂ) ≠ 0 := by exact_mod_cast hPpos.ne'
        push_cast
        field_simp
      rw [smul_eq_mul, hch, hfx, mul_comm]
    rw [Finset.sum_congr rfl (fun x _ => hterm x)]
    rw [sum_zmod_val P (fun y => (G (y : ℤ) : ℂ) * E (y : ℤ))]
    exact range_to_Icc (fun y => (G y : ℂ) * E y) N P (by omega)
      (fun y hy => by simp [hGsupp y hy])
  have hFbig : 8 * η * N ≤ ‖F‖ := by
    rw [hdft, norm_div, Complex.norm_natCast] at hξ
    rw [le_div_iff₀ hPpos] at hξ
    have : (2 * N : ℝ) < P := by exact_mod_cast hP
    nlinarith
  -- Dirichlet approximation
  set Q : ℕ := Nat.sqrt N with hQdef
  have hQpos : 0 < Q := Nat.sqrt_pos.mpr hN
  obtain ⟨j, k, hk0, hkQ, hkα⟩ := Real.exists_int_int_abs_mul_sub_le α hQpos
  obtain ⟨q, hqk⟩ : ∃ q : ℕ, (q : ℤ) = k := ⟨k.toNat, Int.toNat_of_nonneg hk0.le⟩
  have hq1 : 1 ≤ q := by omega
  have hqQ : q ≤ Q := by omega
  set s : ℝ := Real.sqrt N with hs
  have hs2 : s * s = N := Real.mul_self_sqrt hNpos.le
  have hs0 : 0 < s := Real.sqrt_pos.mpr hNpos
  have hQs : (Q : ℝ) ≤ s := Real.nat_sqrt_le_real_sqrt
  have hsQ : s < Q + 1 := Real.real_sqrt_lt_nat_sqrt_succ
  have hqs : (q:ℝ) ≤ s := le_trans (by exact_mod_cast hqQ) hQs
  have hkαq : |(q:ℝ) * α - j| ≤ 1 / (Q + 1) := by
    have : ((k:ℤ):ℝ) = (q:ℝ) := by rw [← hqk, Int.cast_natCast]
    rw [← this]; exact hkα
  -- the progression length
  set M : ℕ := ⌊η * s / 2⌋₊ with hMdef
  have hMle : (M:ℝ) ≤ η * s / 2 := Nat.floor_le (by positivity)
  have hMgt : η * s / 2 < M + 1 := Nat.lt_floor_add_one _
  set u : ℝ := (N:ℝ) ^ ((1:ℝ)/8) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hNpos _
  have hu8 : u ^ 8 = N := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
  have hu1 : 1 ≤ u := Real.one_le_rpow hNr (by norm_num)
  have hsu : s = u ^ 4 := by
    rw [hs, ← hu8, show u ^ 8 = (u ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hηu : 64 ≤ η * u := by
    have h := Real.rpow_le_rpow (by positivity) hNη (by norm_num : (0:ℝ) ≤ 1/8)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h
    norm_num at h
    rw [div_le_iff₀ hη] at h
    linarith
  have hNηu : (N:ℝ) ^ η ≤ u := by
    rw [hu]; exact Real.rpow_le_rpow_of_exponent_le hNr (by linarith)
  have hbigM : 32 * u ^ 3 ≤ η * s / 2 := by
    rw [hsu]
    have : 64 * u ^ 3 ≤ η * u * u ^ 3 := mul_le_mul_of_nonneg_right hηu (by positivity)
    have e : η * u ^ 4 = η * u * u ^ 3 := by ring
    linarith
  have hu3 : u ≤ u ^ 3 := by
    have h2 : 1 ≤ u ^ 2 := one_le_pow₀ hu1
    have : u * 1 ≤ u * u ^ 2 := mul_le_mul_of_nonneg_left h2 hu0.le
    have e : u * u ^ 2 = u ^ 3 := by ring
    linarith
  have hNηM : (N:ℝ) ^ η ≤ M := by linarith
  have hM1 : 1 ≤ M := by
    have : (1:ℝ) ≤ M := by linarith
    exact_mod_cast this
  have hMpos : (0:ℝ) < M := by exact_mod_cast hM1
  -- windows of translates
  obtain ⟨L, hL⟩ : ∃ L : ℤ, L = (q:ℤ) * M := ⟨_, rfl⟩
  have hLr : (L:ℝ) = (q:ℝ) * M := by rw [hL]; push_cast; ring
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  set X : Finset ℤ := Ico (-L) (N:ℤ) with hX
  let S : ℤ → ℝ := fun a => ∑ i ∈ Icc 1 M, G (a + (i:ℤ) * q)
  have hc1 : ∀ i ∈ Icc 1 M, (1:ℤ) ≤ (i:ℤ) * q := by
    intro i hi
    have h1 : (1:ℤ) ≤ i := by exact_mod_cast (mem_Icc.mp hi).1
    have h2 : (1:ℤ) ≤ q := by exact_mod_cast hq1
    calc (1:ℤ) = 1 * 1 := by norm_num
      _ ≤ (i:ℤ) * q := mul_le_mul h1 h2 (by norm_num) (by positivity)
  have hcL : ∀ i ∈ Icc 1 M, (i:ℤ) * q ≤ L := by
    intro i hi
    have h1 : (i:ℤ) ≤ M := by exact_mod_cast (mem_Icc.mp hi).2
    have h2 : (0:ℤ) ≤ q := by positivity
    rw [hL, mul_comm (q:ℤ)]; exact mul_le_mul_of_nonneg_right h1 h2
  have hqM : (q:ℝ) * M ≤ η * N / 2 := by
    calc (q:ℝ) * M ≤ s * (η * s / 2) := mul_le_mul hqs hMle (by positivity) hs0.le
      _ = η * N / 2 := by rw [← hs2]; ring
  have hNM : (N:ℝ) * M / (Q + 1) ≤ η * N / 2 := by
    have hQ1 : (0:ℝ) < Q + 1 := by positivity
    rw [div_le_iff₀ hQ1]
    have : (N:ℝ) * M ≤ s * (Q + 1) * M := by
      apply mul_le_mul_of_nonneg_right _ hMpos.le
      rw [← hs2]; exact mul_le_mul_of_nonneg_left hsQ.le hs0.le
    have h2 : s * M ≤ η * N / 2 := by
      calc s * M ≤ s * (η * s / 2) := mul_le_mul_of_nonneg_left hMle hs0.le
        _ = η * N / 2 := by rw [← hs2]; ring
    nlinarith
  have hS_sum : ∑ a ∈ X, S a = 0 := by
    simp only [S]
    rw [sum_comm]
    apply sum_eq_zero
    intro i hi
    rw [shift_sum G N L _ (hc1 i hi) (hcL i hi) hGsupp, hGsum]
  have havg : (M : ℂ) * F =
      ∑ i ∈ Icc 1 M, ∑ a ∈ X, (G (a + (i:ℤ)*q) : ℂ) * E (a + (i:ℤ)*q) := by
    have : ∀ i ∈ Icc 1 M, ∑ a ∈ X, (G (a + (i:ℤ)*q) : ℂ) * E (a + (i:ℤ)*q) = F := by
      intro i hi
      exact shift_sum (fun y => (G y : ℂ) * E y) N L _ (hc1 i hi) (hcL i hi)
        (fun y hy => by simp [hGsupp y hy])
    rw [sum_congr rfl this, sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
  have hsplit : ∑ i ∈ Icc 1 M, ∑ a ∈ X, (G (a + (i:ℤ)*q) : ℂ) * E (a + (i:ℤ)*q) =
      ∑ a ∈ X, E a * (S a : ℂ) +
        ∑ i ∈ Icc 1 M, ∑ a ∈ X, (G (a + (i:ℤ)*q) : ℂ) * E a * (E ((i:ℤ)*q) - 1) := by
    have e1 : ∀ (i : ℕ) (a : ℤ), (G (a + (i:ℤ)*q) : ℂ) * E (a + (i:ℤ)*q) =
        (G (a + (i:ℤ)*q) : ℂ) * E a + (G (a + (i:ℤ)*q) : ℂ) * E a * (E ((i:ℤ)*q) - 1) := by
      intro i a; rw [hEadd]; ring
    simp only [e1, sum_add_distrib]
    congr 1
    rw [sum_comm]
    apply sum_congr rfl; intro a _
    simp only [S]; push_cast; rw [mul_sum]; apply sum_congr rfl; intro i _; ring
  have hphase : ∀ i ∈ Icc 1 M, ‖E ((i:ℤ)*q) - 1‖ ≤ 2 * π * M / (Q + 1) := by
    intro i hi
    have hiM : (i:ℝ) ≤ M := by exact_mod_cast (mem_Icc.mp hi).2
    have hE : E ((i:ℤ)*q) =
        Complex.exp (Complex.I * ((-(2 * π * (i * ((q:ℝ) * α - j)))) : ℝ)) := by
      simp only [E, θ]
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-((i:ℤ) * j), ?_⟩
      push_cast; ring
    rw [hE]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos Real.pi_pos,
      Nat.abs_cast]
    calc 2 * π * (i * |(q:ℝ) * α - j|) ≤ 2 * π * (M * (1 / (Q + 1))) := by gcongr
      _ = 2 * π * M / (Q + 1) := by ring
  have hbound : (M:ℝ) * ‖F‖ ≤ ∑ a ∈ X, |S a| + M * (N * (2 * π * M / (Q + 1))) := by
    have h1 : (M:ℝ) * ‖F‖ = ‖(M:ℂ) * F‖ := by rw [norm_mul, Complex.norm_natCast]
    rw [h1, havg, hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans (le_of_eq ?_)
      apply sum_congr rfl; intro a _
      rw [norm_mul, hEnorm, one_mul, Complex.norm_real, Real.norm_eq_abs]
    · refine (norm_sum_le _ _).trans ?_
      have : ∀ i ∈ Icc 1 M, ‖∑ a ∈ X, (G (a + (i:ℤ)*q) : ℂ) * E a * (E ((i:ℤ)*q) - 1)‖ ≤
          N * (2 * π * M / (Q + 1)) := by
        intro i hi
        refine (norm_sum_le _ _).trans ?_
        calc ∑ a ∈ X, ‖(G (a + (i:ℤ)*q) : ℂ) * E a * (E ((i:ℤ)*q) - 1)‖
            ≤ ∑ a ∈ X, |G (a + (i:ℤ)*q)| * (2 * π * M / (Q + 1)) := by
              apply sum_le_sum; intro a _
              rw [norm_mul, norm_mul, hEnorm, mul_one, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (hphase i hi) (abs_nonneg _)
          _ = (∑ y ∈ Icc (1:ℤ) N, |G y|) * (2 * π * M / (Q + 1)) := by
              rw [← sum_mul, shift_sum (fun y => |G y|) N L _ (hc1 i hi) (hcL i hi)
                (fun y hy => by simp [hGsupp y hy])]
          _ ≤ N * (2 * π * M / (Q + 1)) := by
              gcongr
              calc ∑ y ∈ Icc (1:ℤ) N, |G y| ≤ ∑ y ∈ Icc (1:ℤ) N, (1:ℝ) :=
                    sum_le_sum (fun y _ => hGabs y)
                _ = N := by simp [Int.card_Icc]
      refine (sum_le_sum this).trans (le_of_eq ?_)
      rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
  have key : ∃ a ∈ X, 0 ≤ a ∧ a + L ≤ N ∧ η * M ≤ S a := by
    by_contra hno
    push Not at hno
    have hSle : ∀ a, S a ≤ M := by
      intro a
      calc S a ≤ ∑ i ∈ Icc 1 M, (1:ℝ) := sum_le_sum (fun i _ => hGle _)
        _ = M := by simp
    have hηM : 0 ≤ η * M := by positivity
    have hpos : ∀ a ∈ X, max (S a) 0 ≤
        η * M + (if 0 ≤ a ∧ a + L ≤ N then (0:ℝ) else (M:ℝ)) := by
      intro a ha
      split_ifs with hin
      · have := hno a ha hin.1 hin.2
        rw [max_le_iff]; constructor <;> linarith
      · rw [max_le_iff]; constructor <;> linarith [hSle a]
    have habs : ∑ a ∈ X, |S a| = 2 * ∑ a ∈ X, max (S a) 0 := by
      have : ∀ a, |S a| = 2 * max (S a) 0 - S a := by
        intro a; rcases le_total 0 (S a) with h | h
        · rw [abs_of_nonneg h, max_eq_left h]; ring
        · rw [abs_of_nonpos h, max_eq_right h]; ring
      simp only [this, sum_sub_distrib, ← mul_sum, hS_sum, sub_zero]
    have hcardX : (X.card : ℝ) = N + q * M := by
      rw [hX, Int.card_Ico]
      have : ((N:ℤ) - -L).toNat = N + L.toNat := by omega
      rw [this]; push_cast
      rw [show ((L.toNat : ℕ) : ℝ) = (L : ℝ) by
        rw [show ((L.toNat : ℕ) : ℝ) = (((L.toNat : ℕ) : ℤ) : ℝ) by push_cast; rfl,
          Int.toNat_of_nonneg hL0], hLr]
    have hcount : ∑ a ∈ X, (if 0 ≤ a ∧ a + L ≤ N then (0:ℝ) else (M:ℝ)) ≤ 2 * (q * M) * M := by
      rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
      have hsub : X.filter (fun a => ¬ (0 ≤ a ∧ a + L ≤ N)) ⊆ Ico (-L) 0 ∪ Ico ((N:ℤ) - L + 1) N := by
        intro a ha
        simp only [hX, mem_filter, mem_Ico, mem_union] at ha ⊢
        omega
      have hc := (card_le_card hsub).trans (card_union_le _ _)
      rw [Int.card_Ico, Int.card_Ico] at hc
      have hc' : (X.filter (fun a => ¬ (0 ≤ a ∧ a + L ≤ N))).card ≤ 2 * L.toNat := by omega
      have hc'' : ((X.filter (fun a => ¬ (0 ≤ a ∧ a + L ≤ N))).card : ℝ) ≤ 2 * (q * M) := by
        have : (((X.filter (fun a => ¬ (0 ≤ a ∧ a + L ≤ N))).card : ℤ) : ℝ) ≤ ((2 * L : ℤ) : ℝ) := by
          exact_mod_cast (show ((X.filter (fun a => ¬ (0 ≤ a ∧ a + L ≤ N))).card : ℤ) ≤ 2 * L by omega)
        push_cast at this; rw [hLr] at this; exact this
      exact mul_le_mul_of_nonneg_right hc'' hMpos.le
    have hsumpos : ∑ a ∈ X, max (S a) 0 ≤ X.card * (η * M) + 2 * (q * M) * M := by
      calc ∑ a ∈ X, max (S a) 0
          ≤ ∑ a ∈ X, (η * M + (if 0 ≤ a ∧ a + L ≤ N then (0:ℝ) else (M:ℝ))) := sum_le_sum hpos
        _ = X.card * (η * M) + ∑ a ∈ X, (if 0 ≤ a ∧ a + L ≤ N then (0:ℝ) else (M:ℝ)) := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul]
        _ ≤ _ := by linarith [hcount]
    rw [habs] at hbound
    rw [hcardX] at hsumpos
    -- arithmetic contradiction
    have p0 : (M:ℝ) * (8 * η * N) ≤ M * ‖F‖ := mul_le_mul_of_nonneg_left hFbig hMpos.le
    have p1 : (q:ℝ) * M * M ≤ η * N / 2 * M := mul_le_mul_of_nonneg_right hqM hMpos.le
    have p2 : η * ((q:ℝ) * M * M) ≤ η * (η * N / 2 * M) := mul_le_mul_of_nonneg_left p1 hη.le
    have p3 : (M:ℝ) * (N * (2 * π * M / (Q + 1))) = 2 * π * M * (N * M / (Q + 1)) := by ring
    have p4 : 2 * π * M * (N * M / (Q + 1)) ≤ 2 * π * M * (η * N / 2) :=
      mul_le_mul_of_nonneg_left hNM (by positivity)
    have p5 : π * (M * (η * N)) ≤ 3.15 * (M * (η * N)) :=
      mul_le_mul_of_nonneg_right Real.pi_lt_d2.le (by positivity)
    have p6 : η * (η * N / 2 * M) ≤ (1/64) * (η * N / 2 * M) :=
      mul_le_mul_of_nonneg_right hη64 (by positivity)
    have p7 : 0 < M * (η * N) := by positivity
    linarith
  obtain ⟨a, haX, ha0, haL, haS⟩ := key
  have hta : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg ha0
  have hmemI : ∀ i ∈ Icc 1 M, a + (i:ℤ) * q ∈ Icc (1:ℤ) N := by
    intro i hi
    have := hc1 i hi; have := hcL i hi
    rw [mem_Icc]; constructor <;> linarith
  refine ⟨a.toNat, q, M, hq1, hM1, hNηM, ?_, ?_⟩
  · intro i hi
    have h := hmemI i hi
    rw [mem_Icc] at h ⊢
    have e : (((a.toNat + i * q : ℕ)) : ℤ) = a + (i:ℤ) * q := by push_cast; rw [hta]
    constructor <;> omega
  · have hSa : S a = (((Icc 1 M).filter fun i => a.toNat + i*q ∈ A).card : ℝ) - δ * M := by
      simp only [S]
      have : ∀ i ∈ Icc 1 M, G (a + (i:ℤ)*q) = (if a.toNat + i*q ∈ A then 1 else 0) - δ := by
        intro i hi
        have hiff : (a + (i:ℤ)*q ∈ A') ↔ (a.toNat + i*q ∈ A) := by
          have e : a + (i:ℤ)*q = ((a.toNat + i*q : ℕ) : ℤ) := by push_cast; rw [hta]
          rw [e]
          simp only [hA', mem_map, Nat.castEmbedding_apply, Nat.cast_inj, exists_eq_right]
        simp only [G, if_pos (hmemI i hi), mul_one]
        rw [if_congr hiff rfl rfl]
      rw [sum_congr rfl this, sum_sub_distrib, sum_boole, sum_const, Nat.card_Icc]
      simp [mul_comm]
    have : η * M ≤ (((Icc 1 M).filter fun i => a.toNat + i*q ∈ A).card : ℝ) - δ * M := hSa ▸ haS
    linarith

end OMA.Erdos138H2Roth


namespace E138Regularity.OrderTwo

open Finset

private def vertexEquiv (s : ℕ) : (Fin s → Bool) ≃ Finset (Fin s) where
  toFun ω := univ.filter (fun i => ω i = true)
  invFun J i := decide (i ∈ J)
  left_inv ω := by
    funext i
    cases hi : ω i <;> simp [hi]
  right_inv J := by
    ext i
    simp

/-- Boolean vertices and subsets give the same unnormalized real Gowers cube. -/
theorem cube_vertex_transport {P s : ℕ} (F : Fin (P + 1) → ℝ) :
    (∑ x : ZMod (P + 1), ∑ h : Fin s → ZMod (P + 1),
      ∏ ω : Fin s → Bool, F (x + ∑ i, if ω i then h i else 0)) =
    ∑ x : Fin (P + 1), ∑ h : Fin s → Fin (P + 1),
      ∏ J : Finset (Fin s), F (x + ∑ i ∈ J, h i) := by
  classical
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro h _
  apply Fintype.prod_equiv (vertexEquiv s)
  intro ω
  congr 2
  change (∑ i, if ω i then h i else 0) =
    ∑ i ∈ univ.filter (fun i => ω i = true), h i
  rw [Finset.sum_filter]

end E138Regularity.OrderTwo

namespace E138Regularity.OrderTwo

private lemma expect_head_tail {G : Type*} [Fintype G] {n : ℕ}
    (F : (Fin (n + 1) → G) → ℝ) :
    (𝔼 h, F h) = 𝔼 v : G, 𝔼 t : Fin n → G, F (Fin.cons v t) := by
  classical
  calc
    _ = 𝔼 p : G × (Fin n → G), F (Fin.cons p.1 p.2) :=
      (Fintype.expect_equiv (Fin.consEquiv fun _ : Fin (n+1) => G) _ _ (fun _ => rfl)).symm
    _ = _ := by
      simpa only [univ_product_univ] using
        (expect_product' (univ : Finset G) (univ : Finset (Fin n → G))
          (fun v t => F (Fin.cons v t)))

private lemma cube_head_tail {G : Type*} [AddCommMonoid G] {n : ℕ}
    (f : G → ℝ) (x v : G) (t : Fin n → G) :
    (∏ w : Fin (n+1) → Bool, f (x + ∑ j, if w j then Fin.cons v t j else 0)) =
      (∏ w : Fin n → Bool, f (x + v + ∑ j, if w j then t j else 0)) *
      (∏ w : Fin n → Bool, f (x + ∑ j, if w j then t j else 0)) := by
  classical
  let F (w : Fin (n+1) → Bool) := f (x + ∑ j, if w j then Fin.cons v t j else 0)
  change (∏ w, F w) = _
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).prod_comp F]
  rw [Fintype.prod_prod_type, Fintype.prod_bool]
  change (∏ w, F (Fin.cons true w)) * (∏ w, F (Fin.cons false w)) = _
  simp only [F, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, if_true, if_false,
    Bool.false_eq_true, zero_add, add_assoc]

/-- Splitting off two directions expresses any real cube average as an average of
four-point parallelogram counts of its remaining multiplicative derivatives. -/
private lemma cube_as_parallelograms {G : Type*} [AddCommMonoid G] [Fintype G]
    (n : ℕ) (f : G → ℝ) (D : (Fin n → G) → G → ℝ)
    (hD : ∀ t x, D t x = ∏ w : Fin n → Bool, f (x + ∑ j, if w j then t j else 0)) :
    (𝔼 x : G, 𝔼 h : Fin (n+2) → G,
      ∏ w : Fin (n+2) → Bool, f (x + ∑ j, if w j then h j else 0)) =
    𝔼 t : Fin n → G, 𝔼 x : G, 𝔼 v : G, 𝔼 u : G,
      D t x * D t (x+v) * D t (x+u) * D t (x+v+u) := by
  classical
  let B (t : Fin n → G) (x v u : G) := D t x * D t (x+v) * D t (x+u) * D t (x+v+u)
  calc
    _ = 𝔼 x : G, 𝔼 v : G, 𝔼 u : G, 𝔼 t : Fin n → G, B t x v u := by
      congr 1; funext x
      rw [expect_head_tail]
      congr 1; funext v
      rw [expect_head_tail]
      congr 1; funext u
      congr 1; funext t
      rw [cube_head_tail, cube_head_tail, cube_head_tail]
      simp only [← hD, B]; ring
    _ = 𝔼 x : G, 𝔼 v : G, 𝔼 t : Fin n → G, 𝔼 u : G, B t x v u := by
      congr 1; funext x; congr 1; funext v; apply Finset.expect_comm
    _ = 𝔼 x : G, 𝔼 t : Fin n → G, 𝔼 v : G, 𝔼 u : G, B t x v u := by
      congr 1; funext x; apply Finset.expect_comm
    _ = _ := Finset.expect_comm _ _ _

private lemma normalized_cube_sum (P n : ℕ) [NeZero P]
    (F : ZMod P → (Fin n → ZMod P) → ℝ) :
    (𝔼 x, 𝔼 h, F x h) = ((P : ℝ) ^ (n+1))⁻¹ * ∑ x, ∑ h, F x h := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, Nat.cast_pow, div_eq_mul_inv, ← Finset.sum_mul, pow_succ, mul_inv_rev]
  ring


/-- The order-two cube on the registered subset indexing is the four-point average. -/
theorem cube_two (P : ℕ) (f : ZMod (P+1) → ℝ) :
    (𝔼 x : ZMod (P+1), 𝔼 v, 𝔼 u, f x * f (x+v) * f (x+u) * f (x+v+u)) =
      (((P+1 : ℕ) : ℝ)^3)⁻¹ *
        ∑ x : Fin (P+1), ∑ h : Fin 2 → Fin (P+1),
          ∏ J : Finset (Fin 2), f (x + ∑ j ∈ J, h j) := by
  have h := cube_as_parallelograms (G := ZMod (P+1)) 0 f (fun _ x => f x)
    (by intro t x; simp)
  have hconst (c : ℝ) : (𝔼 _t : Fin 0 → ZMod (P+1), c) = c := by
    simp [Fintype.expect_eq_sum_div_card, Fintype.card_fun]
  rw [hconst] at h
  rw [← h, normalized_cube_sum]
  apply congrArg (fun z : ℝ => (((P+1 : ℕ) : ℝ)^3)⁻¹ * z)
  exact cube_vertex_transport (P := P) (s := 2) f

/-- One density increment for the registered tolerance at length three. -/
theorem at_three (M P : ℕ) (χ : ℕ → Fin 2) (hM : 0 < M) (hP : 2*M < P+1)
    (hscale : (64 / (1 / 2^45 : ℝ))^8 ≤ (M : ℝ)) :
    let A := (Icc 1 M).filter (fun i => χ i = 0)
    let δ := (A.card : ℝ)/M
    let f : Fin (P+1) → ℝ := fun x =>
      if 1 ≤ x.val ∧ x.val ≤ M then (if χ x.val = 0 then 1 else 0) - δ else 0
    (∑ x : Fin (P+1), ∑ h : Fin 2 → Fin (P+1),
       ∏ J : Finset (Fin 2), f (x + ∑ j ∈ J, h j)) <
      ((P+1 : ℕ) : ℝ)^3 * (1 / 2^21 : ℝ)^4 ∨
    ∃ a d m : ℕ, 1 ≤ d ∧ 1 ≤ m ∧ (M : ℝ)^(1 / 2^45 : ℝ) ≤ (m : ℝ) ∧
      (∀ i ∈ Icc 1 m, a + i*d ∈ Icc 1 M) ∧
      (δ + 1 / 2^45) * (m : ℝ) ≤ (((Icc 1 m).filter (fun i => χ (a+i*d) = 0)).card : ℝ) := by
  classical
  dsimp only
  let A := (Icc 1 M).filter (fun i => χ i = 0)
  let δ : ℝ := (A.card : ℝ) / M
  let f : ZMod (P+1) → ℝ := fun x =>
    if 1 ≤ x.val ∧ x.val ≤ M then (if χ x.val = 0 then 1 else 0) - δ else 0
  let C := ∑ x : Fin (P+1), ∑ h : Fin 2 → Fin (P+1),
      ∏ J : Finset (Fin 2), f (x + ∑ j ∈ J, h j)
  change C < ((P+1 : ℕ) : ℝ)^3 * (1 / 2^21 : ℝ)^4 ∨ _
  by_cases h : C < ((P+1 : ℕ) : ℝ)^3 * (1 / 2^21 : ℝ)^4
  · exact Or.inl h
  right
  have sub : A ⊆ Icc 1 M := filter_subset _ _
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have hδ₀ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1 := by
    apply (div_le_one hM').mpr
    exact_mod_cast (show A.card ≤ M by simpa using card_le_card sub)
  have hf (x : ZMod (P+1)) : |f x| ≤ 1 := by
    dsimp only [f]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hPos : 0 < ((P+1 : ℕ) : ℝ)^3 := by positivity
  have hcube : (1 / 2^21 : ℝ)^4 ≤
      𝔼 x : ZMod (P+1), 𝔼 v, 𝔼 u, f x * f (x+v) * f (x+u) * f (x+v+u) := by
    rw [cube_two P f]
    rw [inv_mul_eq_div]
    apply (le_div_iff₀ hPos).mpr
    simpa only [mul_comm] using (le_of_not_gt h)
  obtain ⟨ξ,hξ⟩ := E138Regularity.fourier_inverse (P+1) f hf _ hcube
  have ξnorm : 4 * (1 / 2^45 : ℝ) ≤ ‖ZMod.dft (fun x => (f x : ℂ)) ξ / ((P+1 : ℕ) : ℂ)‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    exact (by norm_num : (4 * (1 / 2^45 : ℝ))^2 ≤ (1 / 2^21 : ℝ)^4).trans hξ
  have form (x : ZMod (P+1)) : f x =
      (if x.val ∈ A then 1 else 0) - δ * (if x.val ∈ Icc 1 M then 1 else 0) := by
    simp only [f, A, mem_filter, mem_Icc]
    split_ifs <;> simp_all
  obtain ⟨a,d,m,hd,hm,len,fit,den⟩ :=
    OMA.Erdos138H2Roth.roth_increment M (P+1) (1 / 2^45) hM hP
      (by norm_num) (by norm_num) hscale A sub ⟨ξ, by simpa only [form] using ξnorm⟩
  refine ⟨a,d,m,hd,hm,len,fit,?_⟩
  have same : ((Icc 1 m).filter fun i => a + i*d ∈ A) =
      ((Icc 1 m).filter fun i => χ (a + i*d) = 0) := by
    ext i
    constructor
    · intro hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp (mem_filter.mp hi).2).2⟩
    · intro hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1,
        mem_filter.mpr ⟨fit i (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩⟩
  rw [same] at den
  exact den

end E138Regularity.OrderTwo
