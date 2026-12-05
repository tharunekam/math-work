import Mathlib
import FormalConjectures.ErdosProblems.«30»
import FormalConjecturesForMathlib.Combinatorics.Basic

/-!
# Failure of eventual exact doubling for maximal Sidon sets at square lengths

The refuted statement is H1 in upstream reduction
`reductions/Erdos30.erdos_30.R3.H1.R1.lean`, at main commit
`561ab77073cce5db91d06621f892f9242bf2e7f5`. This is a proper auxiliary
of the open asymptotic question. The construction and upper bound have their
own source attributions below. The auxiliary's defining proposition is copied
exactly into `W65.DyadicDisproof.ExactDoubling`.
-/

/-
# Square-input Lindström bound for the canonical finite Sidon capacity

Adapted from lefttosolve2/open-math-agents,
`reductions/Erdos30.erdos_30.R3.lean`, git blob
`527027c56b65e8a934c968e9a5db5846ef609e62`, present at main commit
`7665f8a124fd4882682304c29038b9806944750d`. Reduction by @ubuwaits;
its finite Lindström proof is credited there to @michielkosters via R2.
The four proof bodies below are from that reduction with the capacity
expanded locally, using only the generic Sidon definitions and Mathlib.
-/

namespace W65.SquareUpper

open Filter Set
open scoped Asymptotics

/-- Maximum size of a Sidon subset of the integer interval from 1 to N. -/
noncomputable abbrev capacity (N : ℕ) : ℕ := Finset.maxSidonSubsetCard (Finset.Icc 1 N)

lemma oma_sum_ge_of_pos (D : Finset ℕ) (hD : ∀ x ∈ D, 1 ≤ x) :
    D.card * (D.card + 1) ≤ 2 * ∑ x ∈ D, x := by
  let e := D.orderIsoOfFin rfl
  have hge : ∀ i : ℕ, (hi : i < D.card) → i + 1 ≤ (e ⟨i, hi⟩ : ℕ) := by
    intro i
    induction i with
    | zero =>
      intro hi
      exact hD _ (e ⟨0, hi⟩).2
    | succ i ih =>
      intro hi
      have hi' : i < D.card := by omega
      have hprev := ih hi'
      have hlt : (e ⟨i, hi'⟩ : ℕ) < (e ⟨i + 1, hi⟩ : ℕ) :=
        e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
      omega
  have hsum_eq : ∑ x ∈ D, x = ∑ i : Fin D.card, (e i : ℕ) := by
    rw [← Finset.sum_coe_sort D (fun x => x)]
    exact (Fintype.sum_equiv e.toEquiv (fun i => (e i : ℕ)) (fun x : ↥D => (x : ℕ)) (fun _ => rfl)).symm
  rw [hsum_eq]
  have hle : ∑ i : Fin D.card, (i.val + 1) ≤ ∑ i : Fin D.card, (e i : ℕ) :=
    Finset.sum_le_sum fun i _ => hge i.val i.isLt
  have hid : 2 * ∑ i : Fin D.card, (i.val + 1) = D.card * (D.card + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i + 1)]
    have : 2 * ∑ i ∈ Finset.range D.card, (i + 1) = D.card * (D.card + 1) := by
      induction D.card with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, mul_add, ihm]
        ring
    exact this
  omega

lemma oma_sidon_lindstrom (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N)
    (hS : IsSidon (A : Set ℕ)) :
    (A.card : ℝ) ≤ (N : ℝ).sqrt + (N : ℝ) ^ (4⁻¹ : ℝ) + 1 := by
  by_cases hN0 : N = 0
  · subst hN0
    have hAe : A = ∅ := Finset.subset_empty.mp (by simpa using hA)
    simp [hAe]
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
  have hNreal : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  set k := A.card
  set u : ℝ := (N : ℝ) ^ (4⁻¹ : ℝ)
  set r : ℕ := Nat.floor u + 1
  have hu_nonneg : 0 ≤ u := by positivity
  have hr_gt : u < (r : ℝ) := by
    have := Nat.lt_floor_add_one u
    push_cast [r]
    exact this
  have hr_le : (r : ℝ) ≤ u + 1 := by
    have := Nat.floor_le hu_nonneg
    push_cast [r]
    linarith
  have hr_pos : 1 ≤ r := by omega
  by_cases hkr : k ≤ r
  · have h1 : (k : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hkr
    have h2 : (0 : ℝ) ≤ (N : ℝ).sqrt := Real.sqrt_nonneg _
    linarith
  have hrk : r < k := by omega
  let e := A.orderIsoOfFin rfl
  let a : Fin k → ℕ := fun i => (e i : ℕ)
  have ha_mono : StrictMono a := fun i j hij => e.strictMono hij
  have ha_mem : ∀ i : Fin k, a i ∈ A := fun i => (e i).2
  have ha_le : ∀ i : Fin k, a i ≤ N := fun i => (Finset.mem_Icc.mp (hA (ha_mem i))).2
  let P : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 r).biUnion fun d => (Finset.range (k - d)).image fun j => (d, j)
  have hP_mem : ∀ p ∈ P, 1 ≤ p.1 ∧ p.1 ≤ r ∧ p.2 + p.1 < k := by
    intro ⟨d, j⟩ hp
    simp only [P, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Finset.mem_range] at hp
    rcases hp with ⟨d', ⟨hd1, hd2⟩, j', hj', heq⟩
    rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
    exact ⟨hd1, hd2, by omega⟩
  let diffFn : ℕ × ℕ → ℕ := fun p =>
    if h : p.2 + p.1 < k then a ⟨p.2 + p.1, h⟩ - a ⟨p.2, by omega⟩ else 0
  have hdiff_inj : Set.InjOn diffFn (P : Set (ℕ × ℕ)) := by
    intro ⟨d₁, j₁⟩ h1 ⟨d₂, j₂⟩ h2 heq
    have hm1 := hP_mem (d₁, j₁) (Finset.mem_coe.mp h1)
    have hm2 := hP_mem (d₂, j₂) (Finset.mem_coe.mp h2)
    have hlt1 : a ⟨j₁, by omega⟩ < a ⟨j₁ + d₁, hm1.2.2⟩ :=
      ha_mono (Fin.mk_lt_mk.mpr (by omega))
    have hlt2 : a ⟨j₂, by omega⟩ < a ⟨j₂ + d₂, hm2.2.2⟩ :=
      ha_mono (Fin.mk_lt_mk.mpr (by omega))
    simp only [diffFn, dif_pos hm1.2.2, dif_pos hm2.2.2] at heq
    have hpair := Finset.IsSidon.eq_of_tsub hS
      (ha_mem ⟨j₁ + d₁, hm1.2.2⟩) (ha_mem ⟨j₁, by omega⟩)
      (ha_mem ⟨j₂ + d₂, hm2.2.2⟩) (ha_mem ⟨j₂, by omega⟩)
      hlt1 hlt2 heq
    have hj_eq : j₁ = j₂ := by
      have := ha_mono.injective hpair.2
      exact congrArg Fin.val this
    have hjd_eq : j₁ + d₁ = j₂ + d₂ := by
      have := ha_mono.injective hpair.1
      exact congrArg Fin.val this
    ext <;> omega
  let D : Finset ℕ := P.image diffFn
  have hD_card : D.card = P.card := Finset.card_image_of_injOn hdiff_inj
  have hD_pos : ∀ x ∈ D, 1 ≤ x := by
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨⟨d, j⟩, hp, rfl⟩
    have hm := hP_mem (d, j) hp
    have hlt : a ⟨j, by omega⟩ < a ⟨j + d, hm.2.2⟩ :=
      ha_mono (Fin.mk_lt_mk.mpr (by omega))
    simp only [diffFn, dif_pos hm.2.2]
    omega
  have hP_card : P.card = r * k - r * (r + 1) / 2 := by
    have hdisj : (Finset.Icc 1 r : Set ℕ).PairwiseDisjoint fun d =>
        (Finset.range (k - d)).image fun j => (d, j) := by
      intro d₁ _ d₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro ⟨a₁, b₁⟩ h1 h2
      simp only [Finset.mem_image] at h1 h2
      rcases h1 with ⟨_, _, e1⟩
      rcases h2 with ⟨_, _, e2⟩
      have := congrArg Prod.fst (e1.trans e2.symm)
      exact hne this
    dsimp [P]
    rw [Finset.card_biUnion hdisj]
    have hterm : ∀ d ∈ Finset.Icc 1 r,
        ((Finset.range (k - d)).image fun j => (d, j)).card = k - d := by
      intro d _
      rw [Finset.card_image_of_injective]
      · exact Finset.card_range _
      · intro j₁ j₂ h; exact congrArg Prod.snd h
    rw [Finset.sum_congr rfl hterm]
    have hsum_d : ∑ d ∈ Finset.Icc 1 r, (k - d) = r * k - ∑ d ∈ Finset.Icc 1 r, d := by
      have h1 : ∑ d ∈ Finset.Icc 1 r, (k - d) + ∑ d ∈ Finset.Icc 1 r, d =
          ∑ d ∈ Finset.Icc 1 r, k := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdle : d ≤ k := by
          have := (Finset.mem_Icc.mp hd).2
          omega
        exact Nat.sub_add_cancel hdle
      have h2 : ∑ _d ∈ Finset.Icc 1 r, k = r * k := by
        simp [Nat.card_Icc]
      omega
    have htri : 2 * ∑ d ∈ Finset.Icc 1 r, d = r * (r + 1) := by
      induction r with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_Icc_succ_top (by omega), mul_add, ihm]
        ring
    rw [hsum_d, show ∑ d ∈ Finset.Icc 1 r, d = r * (r + 1) / 2 by omega]
  have h_lower := oma_sum_ge_of_pos D hD_pos
  rw [hD_card] at h_lower
  have hsum_D_eq : ∑ x ∈ D, x = ∑ p ∈ P, diffFn p := Finset.sum_image (fun x hx y hy h => hdiff_inj hx hy h)
  have h_upper_nat : ∑ p ∈ P, diffFn p ≤ (r * (r + 1) / 2) * N := by
    have hdisj : (Finset.Icc 1 r : Set ℕ).PairwiseDisjoint fun d =>
        (Finset.range (k - d)).image fun j => (d, j) := by
      intro d₁ _ d₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro ⟨a₁, b₁⟩ h1 h2
      simp only [Finset.mem_image] at h1 h2
      rcases h1 with ⟨_, _, e1⟩
      rcases h2 with ⟨_, _, e2⟩
      exact hne (congrArg Prod.fst (e1.trans e2.symm))
    dsimp [P]
    rw [Finset.sum_biUnion hdisj]
    have h_each : ∀ d ∈ Finset.Icc 1 r,
        ∑ p ∈ (Finset.range (k - d)).image (fun j => (d, j)), diffFn p ≤ d * N := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hdr : d ≤ r := (Finset.mem_Icc.mp hd).2
      have hdk : d < k := by omega
      rw [Finset.sum_image (fun j₁ _ j₂ _ h => congrArg Prod.snd h)]
      let a' : ℕ → ℝ := fun i => if h : i < k then (a ⟨i, h⟩ : ℝ) else 0
      have hcast_sum : ((∑ j ∈ Finset.range (k - d), diffFn (d, j) : ℕ) : ℝ) =
          ∑ j ∈ Finset.range (k - d), (a' (j + d) - a' j) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        have hjd : j + d < k := by omega
        have hj' : j < k := by omega
        have hle : a ⟨j, hj'⟩ ≤ a ⟨j + d, hjd⟩ :=
          (ha_mono.monotone (Fin.mk_le_mk.mpr (by omega)))
        simp only [diffFn, a', dif_pos hjd, dif_pos hj']
        exact Nat.cast_sub hle
      have htele : ∑ j ∈ Finset.range (k - d), (a' (j + d) - a' j) ≤ (d : ℝ) * (N : ℝ) := by
        rw [Finset.sum_sub_distrib]
        have hshift : ∑ j ∈ Finset.range (k - d), a' (j + d) = ∑ i ∈ Finset.Ico d k, a' i := by
          refine Finset.sum_bij (fun j _ => j + d) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
          · intro j₁ _ j₂ _ h; omega
          · intro i hi; rw [Finset.mem_Ico] at hi; exact ⟨i - d, Finset.mem_range.mpr (by omega), by omega⟩
          · intro _ _; rfl
        rw [hshift]
        have hsplit1 : ∑ i ∈ Finset.Ico d k, a' i =
            ∑ i ∈ (Finset.Ico d k) ∩ (Finset.range (k - d)), a' i +
            ∑ i ∈ (Finset.Ico d k) \ (Finset.range (k - d)), a' i :=
          (Finset.sum_inter_add_sum_sdiff _ _ _).symm
        have hsplit2 : ∑ i ∈ Finset.range (k - d), a' i =
            ∑ i ∈ (Finset.range (k - d)) ∩ (Finset.Ico d k), a' i +
            ∑ i ∈ (Finset.range (k - d)) \ (Finset.Ico d k), a' i :=
          (Finset.sum_inter_add_sum_sdiff _ _ _).symm
        rw [hsplit1, hsplit2, Finset.inter_comm (Finset.range (k - d)) (Finset.Ico d k)]
        have hnonneg : 0 ≤ ∑ i ∈ (Finset.range (k - d)) \ (Finset.Ico d k), a' i := by
          refine Finset.sum_nonneg fun i _ => ?_
          dsimp [a']; split_ifs <;> positivity
        have hsub_ico : (Finset.Ico d k) \ (Finset.range (k - d)) ⊆ Finset.Ico (k - d) k := by
          intro x hx
          simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_range] at hx ⊢
          omega
        have hcard_le : ((Finset.Ico d k) \ (Finset.range (k - d))).card ≤ d := by
          have := Finset.card_le_card hsub_ico
          rw [Nat.card_Ico] at this
          omega
        have hbound : ∑ i ∈ (Finset.Ico d k) \ (Finset.range (k - d)), a' i ≤
            ((Finset.Ico d k) \ (Finset.range (k - d))).card * (N : ℝ) := by
          calc ∑ i ∈ (Finset.Ico d k) \ (Finset.range (k - d)), a' i
            _ ≤ ∑ _i ∈ (Finset.Ico d k) \ (Finset.range (k - d)), (N : ℝ) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hik : i < k := (Finset.mem_Ico.mp (Finset.mem_sdiff.mp hi).1).2
              simp only [a', dif_pos hik]
              exact_mod_cast ha_le ⟨i, hik⟩
            _ = _ := by simp
        have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        have hcard_r : (((Finset.Ico d k) \ (Finset.range (k - d))).card : ℝ) ≤ (d : ℝ) :=
          Nat.cast_le.mpr hcard_le
        nlinarith
      exact_mod_cast hcast_sum.symm ▸ htele
    calc ∑ d ∈ Finset.Icc 1 r, ∑ p ∈ (Finset.range (k - d)).image (fun j => (d, j)), diffFn p
      _ ≤ ∑ d ∈ Finset.Icc 1 r, d * N := Finset.sum_le_sum h_each
      _ = (∑ d ∈ Finset.Icc 1 r, d) * N := (Finset.sum_mul _ _ _).symm
      _ = (r * (r + 1) / 2) * N := by
        congr 1
        have htri : 2 * ∑ d ∈ Finset.Icc 1 r, d = r * (r + 1) := by
          induction r with
          | zero => simp
          | succ m ihm =>
            rw [Finset.sum_Icc_succ_top (by omega), mul_add, ihm]
            ring
        omega
  have hineq_nat : P.card * (P.card + 1) ≤ r * (r + 1) * N := by
    have h1 : P.card * (P.card + 1) ≤ 2 * (r * (r + 1) / 2 * N) := by linarith
    have heven : 2 ∣ r * (r + 1) := Nat.even_mul_succ_self r |>.two_dvd
    have h2 : 2 * (r * (r + 1) / 2 * N) = r * (r + 1) * N := by
      rw [← mul_assoc, Nat.mul_div_cancel' heven]
    linarith
  have hP_real : (P.card : ℝ) = (r : ℝ) * (k : ℝ) - (r : ℝ) * ((r : ℝ) + 1) / 2 := by
    have heven : 2 ∣ r * (r + 1) := Nat.even_mul_succ_self r |>.two_dvd
    have hle : r * (r + 1) / 2 ≤ r * k := by
      have : r * (r + 1) ≤ 2 * (r * k) := by
        nlinarith [show r + 1 ≤ k by omega]
      exact Nat.div_le_of_le_mul this
    rw [hP_card, Nat.cast_sub hle, Nat.cast_div heven (by norm_num)]
    push_cast
    ring
  have hineq_real : (P.card : ℝ) ^ 2 ≤ (r : ℝ) * ((r : ℝ) + 1) * (N : ℝ) := by
    have h1 : (P.card : ℝ) * ((P.card : ℝ) + 1) ≤ (r : ℝ) * ((r : ℝ) + 1) * (N : ℝ) := by
      exact_mod_cast hineq_nat
    have hPnn : (0 : ℝ) ≤ (P.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  by_contra! hgt
  have hu2 : u ^ 2 = (N : ℝ).sqrt := by
    dsimp [u]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hNreal.le]
    norm_num
  have hu4 : u ^ 4 = (N : ℝ) := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = ((N : ℝ).sqrt) ^ 2 := by rw [hu2]
      _ = (N : ℝ) := Real.sq_sqrt hNreal.le
  have hr_pos_r : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hP_gt : (r : ℝ) * ((N : ℝ).sqrt + u / 2) < (P.card : ℝ) := by
    rw [hP_real]
    nlinarith
  have hsqrt_nn : 0 ≤ (N : ℝ).sqrt := Real.sqrt_nonneg _
  have hP_sq_gt : (r : ℝ) ^ 2 * ((N : ℝ) + u * (N : ℝ).sqrt + u ^ 2 / 4) < (P.card : ℝ) ^ 2 := by
    have hpos_lhs : 0 ≤ (r : ℝ) * ((N : ℝ).sqrt + u / 2) := by positivity
    have h1 : ((r : ℝ) * ((N : ℝ).sqrt + u / 2)) ^ 2 < (P.card : ℝ) ^ 2 := by
      nlinarith
    have h2 : ((r : ℝ) * ((N : ℝ).sqrt + u / 2)) ^ 2 =
        (r : ℝ) ^ 2 * ((N : ℝ) + u * (N : ℝ).sqrt + u ^ 2 / 4) := by
      have : ((N : ℝ).sqrt) ^ 2 = (N : ℝ) := Real.sq_sqrt hNreal.le
      calc ((r : ℝ) * ((N : ℝ).sqrt + u / 2)) ^ 2
        _ = (r : ℝ) ^ 2 * (((N : ℝ).sqrt) ^ 2 + u * (N : ℝ).sqrt + u ^ 2 / 4) := by ring
        _ = (r : ℝ) ^ 2 * ((N : ℝ) + u * (N : ℝ).sqrt + u ^ 2 / 4) := by rw [this]
    linarith
  have h_gap : (r : ℝ) * ((r : ℝ) + 1) * (N : ℝ) <
      (r : ℝ) ^ 2 * ((N : ℝ) + u * (N : ℝ).sqrt + u ^ 2 / 4) := by
    have hu_pos : 0 < u := Real.rpow_pos_of_pos hNreal _
    have hsqrt_pos : 0 < (N : ℝ).sqrt := Real.sqrt_pos.mpr hNreal
    have hru : (N : ℝ) < (r : ℝ) * u * (N : ℝ).sqrt := by
      have hNeq : (N : ℝ) = u * u * (N : ℝ).sqrt := by
        calc (N : ℝ) = ((N : ℝ).sqrt) ^ 2 := (Real.sq_sqrt hNreal.le).symm
          _ = (N : ℝ).sqrt * (N : ℝ).sqrt := sq _
          _ = u ^ 2 * (N : ℝ).sqrt := by rw [hu2]
          _ = u * u * (N : ℝ).sqrt := by ring
      nlinarith
    have : 0 ≤ (r : ℝ) ^ 2 * (u ^ 2 / 4) := by positivity
    nlinarith
  linarith

theorem lindstrom_bound : ∀ N : ℕ, (capacity N : ℝ) ≤ Real.sqrt N + (N : ℝ) ^ (4⁻¹ : ℝ) + 1 := by
  intro N
  dsimp [capacity, Finset.maxSidonSubsetCard]
  have hsup : ((Finset.Icc 1 N).powerset.filter fun B : Finset ℕ => IsSidon (B : Set ℕ)).sup
      Finset.card ≤ Nat.floor ((N : ℝ).sqrt + (N : ℝ) ^ (4⁻¹ : ℝ) + 1) := by
    refine Finset.sup_le fun B hB => ?_
    rw [Finset.mem_filter, Finset.mem_powerset] at hB
    have hle := oma_sidon_lindstrom N B hB.1 hB.2
    exact Nat.le_floor hle
  have hle_real : ((Finset.maxSidonSubsetCard (Finset.Icc 1 N) : ℕ) : ℝ) ≤
      (N : ℝ).sqrt + (N : ℝ) ^ (4⁻¹ : ℝ) + 1 := by
    have h1 := Nat.cast_le (α := ℝ).mpr hsup
    have h2 : (Nat.floor ((N : ℝ).sqrt + (N : ℝ) ^ (4⁻¹ : ℝ) + 1) : ℝ) ≤
        (N : ℝ).sqrt + (N : ℝ) ^ (4⁻¹ : ℝ) + 1 :=
      Nat.floor_le (by positivity)
    exact h1.trans h2
  exact_mod_cast hle_real

lemma square_upper (m : ℕ) : (capacity (m ^ 2) : ℝ) ≤ m + Real.sqrt m + 1 := by
  have h := lindstrom_bound (m ^ 2)
  push_cast at h
  rw [Real.sqrt_sq (Nat.cast_nonneg m)] at h
  have heq : ((m : ℝ) ^ 2) ^ (4⁻¹ : ℝ) = Real.sqrt m := by
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg m), Real.sqrt_eq_rpow]
    norm_num
  rwa [heq] at h

#print axioms lindstrom_bound
#print axioms square_upper

end W65.SquareUpper

/-
The finite-field part adapts the construction by @kenanwienberg from the
open-math-agents repository, licensed under the Apache License, Version 2.0.
Upstream source: reductions/Erdos30.erdos_30.R1.lean, blob
bcde1db9ffe03f738cd0bc76a930eeb0c3533e1b. The closed-period lift and all
subsequent deductions are modifications to that construction.
https://www.apache.org/licenses/LICENSE-2.0
-/

/- A Bose ruler of prime-power order has an integer lift with one additional mark at the
closed endpoint of the period. Its two endpoint marks have the same cyclic residue. -/

namespace W65.BoseLift

lemma card_le_h {N : ℕ} {A : Finset ℕ} (hS : IsSidon (A : Set ℕ))
    (hA : A ⊆ Finset.Icc 1 N) : A.card ≤ Erdos30.h N := by
  unfold Erdos30.h Finset.maxSidonSubsetCard
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA, hS⟩)

/-- Folding a single pair of positions preserves uniqueness of integer pair sums once
the folded pair has been identified. -/
private theorem unfold_pairs {L a b c d : ℕ} (eq : a + c = b + d)
    (first : (if a = L then 1 else a) = (if b = L then 1 else b))
    (second : (if c = L then 1 else c) = (if d = L then 1 else d)) :
    (a = b ∧ c = d) ∨ (a = d ∧ c = b) := by
  split_ifs at first second <;> omega

/-- The closed-period lift of the Bose packing gives q+1 ordinary Sidon marks in
[1,q²] for every prime power q. -/
theorem bose_closed {q : ℕ} (hq : IsPrimePow q) : q + 1 ≤ Erdos30.h (q ^ 2) := by
  classical
  rw [isPrimePow_nat_iff] at hq
  obtain ⟨p, r, hp, hr, hpr⟩ := hq
  have : Fact p.Prime := ⟨hp⟩
  let L := GaloisField p (2 * r)
  let : Fintype L := Fintype.ofFinite (GaloisField p (2 * r))
  have h2r : 2 * r ≠ 0 := by omega
  have hcardL : Nat.card L = q ^ 2 := by
    rw [GaloisField.card p (2 * r) h2r, ← hpr, ← pow_mul, mul_comm]
  have hq2 : 2 ≤ q := by
    rw [← hpr]
    exact le_trans hp.two_le (Nat.le_self_pow hr.ne' p)
  have hcardU : Nat.card Lˣ = q ^ 2 - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hcardL]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Lˣ)
  have hord : orderOf g = q ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcardU]
  have hg_pow_ne : (g : L) ^ q ≠ (g : L) := by
    intro heq
    have h1 : g ^ (q - 1) = 1 := by
      apply Units.ext
      have hmul : (g : L) ^ (q - 1) * (g : L) = 1 * (g : L) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega), heq, one_mul]
      exact mul_right_cancel₀ g.ne_zero (by simpa using hmul)
    have hdvd : orderOf g ∣ q - 1 := orderOf_dvd_of_pow_eq_one h1
    have hle : orderOf g ≤ q - 1 := Nat.le_of_dvd (by omega) hdvd
    rw [hord] at hle
    have hq_sq : 1 ≤ q ^ 2 := by nlinarith
    have hle' : q ^ 2 ≤ q := by omega
    nlinarith
  have hadd_pow : ∀ x y : L, (x + y) ^ q = x ^ q + y ^ q := by
    intro x y
    rw [← hpr, add_pow_char_pow]
  let F : Finset L := insert 0 ((Finset.range (q - 1)).image fun k ↦ (((g ^ (q + 1)) ^ k : Lˣ) : L))
  have hF_fix : ∀ c ∈ F, c ^ q = c := by
    intro c hc
    rw [Finset.mem_insert, Finset.mem_image] at hc
    rcases hc with rfl | ⟨k, _, rfl⟩
    · exact zero_pow (by omega)
    · have hbase : (g ^ (q + 1)) ^ q = g ^ (q + 1) := by
        rw [← pow_mul]
        have hexp : (q + 1) * q = (q ^ 2 - 1) + (q + 1) := by
          zify [show 1 ≤ q ^ 2 by nlinarith]
          ring
        rw [hexp, pow_add, ← hord, pow_orderOf_eq_one, one_mul]
      have hpow : ((g ^ (q + 1)) ^ k) ^ q = (g ^ (q + 1)) ^ k := by
        rw [← pow_mul, mul_comm k q, pow_mul, hbase]
      exact_mod_cast congrArg Units.val hpow
  have hF_card : F.card = q := by
    have h0 : (0 : L) ∉ (Finset.range (q - 1)).image fun k ↦ (((g ^ (q + 1)) ^ k : Lˣ) : L) := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro k _ hk
      exact Units.ne_zero _ hk
    rw [Finset.card_insert_of_notMem h0, Finset.card_image_of_injOn]
    · rw [Finset.card_range]
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
      wlog hle : k₁ ≤ k₂ generalizing k₁ k₂
      · exact (this hk₂ hk₁ heq.symm (by omega)).symm
      have hu : (g ^ (q + 1)) ^ k₁ = (g ^ (q + 1)) ^ k₂ := Units.ext heq
      have h1 : g ^ ((q + 1) * (k₂ - k₁)) = 1 := by
        rw [pow_mul]
        have hmul : (g ^ (q + 1)) ^ k₁ * (g ^ (q + 1)) ^ (k₂ - k₁) = (g ^ (q + 1)) ^ k₁ * 1 := by
          rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, hu]
        exact mul_left_cancel hmul
      have hdvd : q ^ 2 - 1 ∣ (q + 1) * (k₂ - k₁) := by
        rw [← hord]
        exact orderOf_dvd_of_pow_eq_one h1
      have hfac : q ^ 2 - 1 = (q + 1) * (q - 1) := by
        zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]
        ring
      rw [hfac] at hdvd
      have hdvd' : q - 1 ∣ k₂ - k₁ := (Nat.mul_dvd_mul_iff_left (by omega)).mp hdvd
      have hzero : k₂ - k₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' (by omega)
      omega
  have hne_zero : ∀ c ∈ F, (g : L) + c ≠ 0 := by
    intro c hc hzero
    have h1 : ((g : L) + c) ^ q = 0 := by rw [hzero, zero_pow (by omega)]
    rw [hadd_pow, hF_fix c hc] at h1
    apply hg_pow_ne
    linear_combination h1 - hzero
  have hex_log : ∀ c ∈ F, ∃ a ∈ Finset.Icc 1 (q ^ 2 - 1), (g : L) ^ a = (g : L) + c := by
    intro c hc
    let u : Lˣ := Units.mk0 ((g : L) + c) (hne_zero c hc)
    obtain ⟨m, hm⟩ := hg u
    have hpos : 0 < orderOf g := by
      rw [hord]
      have : 4 ≤ q ^ 2 := by nlinarith
      omega
    have hfin : ∃ k : ℕ, k < orderOf g ∧ g ^ k = u := by
      refine ⟨(m % (orderOf g : ℤ)).toNat, ?_, ?_⟩
      · have hlt := Int.emod_lt_of_pos m (Int.natCast_pos.mpr hpos)
        have hnn := Int.emod_nonneg m (Int.natCast_ne_zero.mpr hpos.ne')
        omega
      · have hnn := Int.emod_nonneg m (Int.natCast_ne_zero.mpr hpos.ne')
        rw [← zpow_natCast, Int.toNat_of_nonneg hnn, zpow_mod_orderOf]
        exact hm
    obtain ⟨k, hk, hgk⟩ := hfin
    rw [hord] at hk
    by_cases hk0 : k = 0
    · refine ⟨q ^ 2 - 1, Finset.mem_Icc.mpr ⟨by rw [← hord]; omega, le_rfl⟩, ?_⟩
      have hu1 : u = 1 := by rw [← hgk, hk0, pow_zero]
      have hg1 : g ^ (q ^ 2 - 1) = 1 := by rw [← hord, pow_orderOf_eq_one]
      have := congrArg Units.val (hg1.trans hu1.symm)
      simpa [u] using this
    · refine ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      have := congrArg Units.val hgk
      simpa [u] using this
  have hq_sq : 4 ≤ q ^ 2 := by nlinarith
  let f : L → ℕ := fun c ↦
    if c = 0 then 1 else if hc : c ∈ F then Classical.choose (hex_log c hc) else 0
  have hf_zero : f 0 = 1 := by simp [f]
  have hf_mem : ∀ c ∈ F, f c ∈ Finset.Icc 1 (q ^ 2 - 1) := by
    intro c hc
    by_cases hz : c = 0
    · rw [hz, hf_zero]
      exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    · simp only [f, if_neg hz, dif_pos hc]
      exact (Classical.choose_spec (hex_log c hc)).1
  have hf_pow : ∀ c ∈ F, (g : L) ^ f c = (g : L) + c := by
    intro c hc
    by_cases hz : c = 0
    · simp [hz, hf_zero]
    · simp only [f, if_neg hz, dif_pos hc]
      exact (Classical.choose_spec (hex_log c hc)).2
  let A : Finset ℕ := F.image f
  have hA_sub : A ⊆ Finset.Icc 1 (q ^ 2 - 1) := by
    intro a ha
    rw [Finset.mem_image] at ha
    obtain ⟨c, hc, rfl⟩ := ha
    exact hf_mem c hc
  have hA_card : A.card = q := by
    rw [Finset.card_image_of_injOn, hF_card]
    intro c₁ hc₁ c₂ hc₂ heq
    have h1 := hf_pow c₁ hc₁
    have h2 := hf_pow c₂ hc₂
    rw [heq] at h1
    exact add_left_cancel (h1.symm.trans h2)
  have hA_prod : ∀ a₁ ∈ A, ∀ b₁ ∈ A, ∀ a₂ ∈ A, ∀ b₂ ∈ A,
      (g : L) ^ a₁ * (g : L) ^ a₂ = (g : L) ^ b₁ * (g : L) ^ b₂ →
      (a₁ = b₁ ∧ a₂ = b₂) ∨ (a₁ = b₂ ∧ a₂ = b₁) := by
    intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hsum
    simp only [A, Finset.mem_image] at ha₁ hb₁ ha₂ hb₂
    obtain ⟨c₁, hc₁, rfl⟩ := ha₁
    obtain ⟨d₁, hd₁, rfl⟩ := hb₁
    obtain ⟨c₂, hc₂, rfl⟩ := ha₂
    obtain ⟨d₂, hd₂, rfl⟩ := hb₂
    have hprod : ((g : L) + c₁) * ((g : L) + c₂) = ((g : L) + d₁) * ((g : L) + d₂) := by
      simpa only [hf_pow c₁ hc₁, hf_pow c₂ hc₂, hf_pow d₁ hd₁, hf_pow d₂ hd₂] using hsum
    have hlin : (c₁ + c₂) * (g : L) + c₁ * c₂ = (d₁ + d₂) * (g : L) + d₁ * d₂ := by
      linear_combination hprod
    have hlin_q : (c₁ + c₂) * (g : L) ^ q + c₁ * c₂ = (d₁ + d₂) * (g : L) ^ q + d₁ * d₂ := by
      have h := congrArg (fun x : L ↦ x ^ q) hlin
      simp only [hadd_pow, mul_pow, hF_fix c₁ hc₁, hF_fix c₂ hc₂, hF_fix d₁ hd₁, hF_fix d₂ hd₂] at h
      exact h
    have hdiff : (c₁ + c₂ - (d₁ + d₂)) * ((g : L) ^ q - (g : L)) = 0 := by
      linear_combination hlin_q - hlin
    have hsum_c : c₁ + c₂ = d₁ + d₂ := by
      rcases mul_eq_zero.mp hdiff with h | h
      · exact sub_eq_zero.mp h
      · exact (hg_pow_ne (sub_eq_zero.mp h)).elim
    have hprod_c : c₁ * c₂ = d₁ * d₂ := by
      linear_combination hlin - (g : L) * hsum_c
    have hquad : (c₁ - d₁) * (c₁ - d₂) = 0 := by
      linear_combination c₁ * hsum_c - hprod_c
    rcases mul_eq_zero.mp hquad with h | h
    · have h1 : c₁ = d₁ := sub_eq_zero.mp h
      have h2 : c₂ = d₂ := by linear_combination hsum_c - h1
      exact Or.inl ⟨congrArg f h1, congrArg f h2⟩
    · have h1 : c₁ = d₂ := sub_eq_zero.mp h
      have h2 : c₂ = d₁ := by linear_combination hsum_c - h1
      exact Or.inr ⟨congrArg f h1, congrArg f h2⟩
  have one_mem : 1 ∈ A := Finset.mem_image.mpr ⟨0, by simp [F], hf_zero⟩
  have fresh : q ^ 2 ∉ A := by
    intro hm
    have := (Finset.mem_Icc.mp (hA_sub hm)).2
    omega
  let T := insert (q ^ 2) A
  let fold : ℕ → ℕ := fun a => if a = q ^ 2 then 1 else a
  have fold_mem {a : ℕ} (ha : a ∈ T) : fold a ∈ A := by
    rcases Finset.mem_insert.mp ha with h | h
    · simpa [fold, h] using one_mem
    · have ne : a ≠ q ^ 2 := fun eq => fresh (eq ▸ h)
      simpa [fold, ne] using h
  have lift_pow : (g : L) ^ (q ^ 2) = (g : L) := by
    have base : (g : L) ^ (orderOf g) = 1 := by
      calc
        (g : L) ^ orderOf g = (Units.coeHom L) (g ^ orderOf g) :=
          (map_pow (Units.coeHom L) g (orderOf g)).symm
        _ = 1 := by rw [pow_orderOf_eq_one, map_one]
    calc
      (g : L) ^ (q ^ 2) = (g : L) ^ (orderOf g + 1) := by rw [hord]; congr 1; omega
      _ = (g : L) := by rw [pow_succ, base, one_mul]
  have fold_pow (a : ℕ) : (g : L) ^ fold a = (g : L) ^ a := by
    by_cases h : a = q ^ 2
    · simp [fold, h, lift_pow]
    · simp [fold, h]
  have sidon : IsSidon (T : Set ℕ) := by
    intro a ha b hb c hc d hd eq
    have prod : (g : L) ^ fold a * (g : L) ^ fold c =
        (g : L) ^ fold b * (g : L) ^ fold d := by
      simp only [fold_pow, ← pow_add, eq]
    rcases hA_prod _ (fold_mem ha) _ (fold_mem hb) _ (fold_mem hc) _ (fold_mem hd) prod with h | h
    · exact unfold_pairs eq h.1 h.2
    · exact (unfold_pairs (show a + c = d + b by omega) h.1 h.2).symm
  have sub : T ⊆ Finset.Icc 1 (q ^ 2) := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | hm
    · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    · obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp (hA_sub hm)
      exact Finset.mem_Icc.mpr ⟨lo, by omega⟩
  have count : T.card = q + 1 := by simp [T, fresh, hA_card]
  rw [← count]
  exact card_le_h sidon sub

/-- Infinitely far out, a square has at least one mark in excess of its square root. -/
theorem cofinal_square_excess (B : ℕ) : ∃ q ≥ B, q + 1 ≤ Erdos30.h (q ^ 2) := by
  obtain ⟨q, large, prime⟩ := Nat.exists_infinite_primes B
  exact ⟨q, large, bose_closed prime.isPrimePow⟩

#print axioms bose_closed
#print axioms cofinal_square_excess

end W65.BoseLift

/- A finite obstruction to exact doubling for integer-valued extremal functions. -/

namespace W65.DyadicDrop

/-- A single positive integral excess cannot survive every doubling through the scale
`2 ^ J ≥ 4 * q` under the square-point Lindström upper estimate. Only the terminal upper
estimate is required. -/
theorem exists_drop (H : ℕ → ℕ) {q J : ℕ} (hq : 2 ≤ q)
    (initial : q + 1 ≤ H q) (scale : 4 * q ≤ 2 ^ J)
    (terminal : (H (2 ^ J * q) : ℝ) ≤ (2 ^ J * q : ℕ) + Real.sqrt (2 ^ J * q : ℕ) + 1) :
    ∃ j < J, H (2 ^ (j + 1) * q) < 2 * H (2 ^ j * q) := by
  by_contra! no_drop
  have grows : ∀ j ≤ J, 2 ^ j * (q + 1) ≤ H (2 ^ j * q) := by
    intro j
    induction j with
    | zero =>
      intro _
      simpa using initial
    | succ j ih =>
      intro hj
      have prev := ih (by omega)
      have step := no_drop j (by omega)
      calc
        2 ^ (j + 1) * (q + 1) = 2 * (2 ^ j * (q + 1)) := by ring
        _ ≤ 2 * H (2 ^ j * q) := Nat.mul_le_mul_left 2 prev
        _ ≤ H (2 ^ (j + 1) * q) := step
  let t : ℕ := 2 ^ J
  have large : 4 * q ≤ t := scale
  have tlarge : 8 ≤ t := by omega
  have base : (t : ℝ) * ((q : ℝ) + 1) ≤ (H (t * q) : ℝ) := by
    exact_mod_cast grows J le_rfl
  have ub : (H (t * q) : ℝ) ≤ (t : ℝ) * q + Real.sqrt ((t : ℝ) * q) + 1 := by
    simpa only [Nat.cast_mul] using terminal
  have scale' : (4 : ℝ) * q ≤ (t : ℝ) := by exact_mod_cast large
  have eight : (8 : ℝ) ≤ (t : ℝ) := by exact_mod_cast tlarge
  have sqbound : (t : ℝ) * q ≤ ((t : ℝ) / 2) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ (t : ℝ) by positivity) (sub_nonneg.mpr scale')]
  have rootbound : Real.sqrt ((t : ℝ) * q) ≤ (t : ℝ) / 2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, sqbound⟩
  linarith

#print axioms exists_drop

end W65.DyadicDrop

namespace W65.DyadicDisproof

/-- The precise auxiliary that occurs as H1 in Erdos30.erdos_30.R3.H1.R1. -/
def ExactDoubling : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    2 * (Erdos30.h (m ^ 2) : ℝ) ≤ Erdos30.h ((2 * m) ^ 2)

/-- A cofinal integral excess and the square-point upper bound force the failure
of the auxiliary's eventual inequality. -/
theorem not_exact_doubling_of_bounds
    (lower : ∀ B : ℕ, ∃ q ≥ B, q + 1 ≤ Erdos30.h (q ^ 2))
    (upper : ∀ m : ℕ, (Erdos30.h (m ^ 2) : ℝ) ≤ m + Real.sqrt m + 1) :
    ¬ ExactDoubling := by
  intro eventual
  obtain ⟨K, at_double⟩ := eventual 1 (by norm_num)
  obtain ⟨q, large, initial⟩ := lower (max K 2)
  have Kq := (le_max_left K 2).trans large
  have q2 := (le_max_right K 2).trans large
  let J := 4 * q
  have scale : 4 * q ≤ 2 ^ J := (4 * q).lt_two_pow_self.le
  obtain ⟨j, _, drop⟩ := W65.DyadicDrop.exists_drop
    (fun m => Erdos30.h (m ^ 2)) q2 initial scale (upper (2 ^ J * q))
  let n := 2 ^ j * q
  have powPos : 0 < (2 : ℕ) ^ j := by positivity
  have qn : q ≤ n := by
    calc
      q = 1 * q := (one_mul q).symm
      _ ≤ 2 ^ j * q := Nat.mul_le_mul_right q (by omega)
  have accepted := at_double n (Kq.trans qn)
  have acceptedNat : 2 * Erdos30.h (n ^ 2) ≤ Erdos30.h ((2 * n) ^ 2) := by
    exact_mod_cast accepted
  have rewrite_next : 2 ^ (j + 1) * q = 2 * n := by dsimp [n]; ring
  change Erdos30.h ((2 ^ (j + 1) * q) ^ 2) < 2 * Erdos30.h (n ^ 2) at drop
  rw [rewrite_next] at drop
  exact (not_lt_of_ge acceptedNat) drop

#print axioms not_exact_doubling_of_bounds

end W65.DyadicDisproof

namespace W65.DyadicDisproof

/-- Eventual exact doubling at square lengths fails for the Sidon capacity. -/
theorem not_exact_doubling : ¬ ExactDoubling :=
  not_exact_doubling_of_bounds W65.BoseLift.cofinal_square_excess W65.SquareUpper.square_upper

#print axioms not_exact_doubling
end W65.DyadicDisproof
