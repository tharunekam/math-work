import OMAStatements.S_oeis_a401119
import Mathlib

/-! Source-preserving bounded research integration for oeis-a401119 (@max-otc). Field symmetries, relative orthogonality, and base-four digit bounds. -/

namespace MathFleet.W23.A401119

section

variable {K : Type*} [Field K]

def differenceFiber (d : ℕ) (a b : K) : Set K :=
  {x : K | (x + a) ^ d + x ^ d = b}

theorem difference_scale (d : ℕ) (a x : K) :
    (a * x + a) ^ d + (a * x) ^ d =
      a ^ d * ((x + 1) ^ d + x ^ d) := by
  rw [show a * x + a = a * (x + 1) by ring]
  rw [mul_pow, mul_pow, mul_add]

def fiberScalingEquiv (d : ℕ) (a b : K) (ha : a ≠ 0) :
    differenceFiber d (1 : K) b ≃ differenceFiber d a (a ^ d * b) where
  toFun x := by
    refine ⟨a * (x : K), ?_⟩
    change (a * (x : K) + a) ^ d + (a * (x : K)) ^ d = a ^ d * b
    rw [difference_scale]
    exact congrArg (fun z : K => a ^ d * z) x.property
  invFun y := by
    refine ⟨a⁻¹ * (y : K), ?_⟩
    change (a⁻¹ * (y : K) + 1) ^ d + (a⁻¹ * (y : K)) ^ d = b
    have hs := difference_scale d a (a⁻¹ * (y : K))
    have hc : a * (a⁻¹ * (y : K)) = (y : K) := by
      simp [ha]
    rw [hc] at hs
    have hy : ((y : K) + a) ^ d + (y : K) ^ d = a ^ d * b := y.property
    exact mul_left_cancel₀ (pow_ne_zero d ha) (hs.symm.trans hy)
  left_inv := by
    intro x
    apply Subtype.ext
    change a⁻¹ * (a * (x : K)) = (x : K)
    simp [ha]
  right_inv := by
    intro y
    apply Subtype.ext
    change a * (a⁻¹ * (y : K)) = (y : K)
    simp [ha]

theorem ncard_differenceFiber_scale (d : ℕ) (a b : K) (ha : a ≠ 0) :
    (differenceFiber d a (a ^ d * b)).ncard =
      (differenceFiber d (1 : K) b).ncard := by
  exact (Set.ncard_congr' (fiberScalingEquiv d a b ha)).symm

theorem ncard_differenceFiber_normalize (d : ℕ) (a b : K) (ha : a ≠ 0) :
    (differenceFiber d a b).ncard =
      (differenceFiber d (1 : K) ((a ^ d)⁻¹ * b)).ncard := by
  have h := ncard_differenceFiber_scale d a ((a ^ d)⁻¹ * b) ha
  have hc : a ^ d * ((a ^ d)⁻¹ * b) = b := by
    simp [pow_ne_zero d ha]
  rw [hc] at h
  exact h

theorem diffUnif_eq_normalized (n d : ℕ) :
    OMA.S_oeis_a401119.diffUnif n d =
      sSup {m : ℕ | ∃ b : GaloisField 2 n,
        m = Set.ncard {x : GaloisField 2 n | (x + 1) ^ d + x ^ d = b}} := by
  unfold OMA.S_oeis_a401119.diffUnif
  apply congrArg sSup
  ext m
  constructor
  · rintro ⟨a, ha, b, rfl⟩
    exact ⟨(a ^ d)⁻¹ * b, ncard_differenceFiber_normalize d a b ha⟩
  · rintro ⟨b, rfl⟩
    exact ⟨1, one_ne_zero, b, rfl⟩

theorem diffUnif_le_card (n d : ℕ) :
    OMA.S_oeis_a401119.diffUnif n d ≤ Nat.card (GaloisField 2 n) := by
  unfold OMA.S_oeis_a401119.diffUnif
  refine csSup_le ?_ ?_
  · exact ⟨Set.ncard {x : GaloisField 2 n | (x + 1) ^ d + x ^ d = 0},
      1, one_ne_zero, 0, rfl⟩
  · rintro m ⟨a, ha, b, rfl⟩
    exact Set.ncard_le_card _

theorem diffUnif_le_pow (n d : ℕ) (hn : n ≠ 0) :
    OMA.S_oeis_a401119.diffUnif n d ≤ 2 ^ n := by
  rw [← GaloisField.card 2 n hn]
  exact diffUnif_le_card n d

variable [CharP K 2]

theorem difference_frobenius (d k : ℕ) (a x : K) :
    (x + a) ^ (2 ^ k * d) + x ^ (2 ^ k * d) =
      iterateFrobenius K 2 k ((x + a) ^ d + x ^ d) := by
  rw [map_add]
  simp only [iterateFrobenius_def, ← pow_mul, Nat.mul_comm d]

theorem differenceFiber_frobenius (d k : ℕ) (a b : K) :
    differenceFiber (2 ^ k * d) a (iterateFrobenius K 2 k b) =
      differenceFiber d a b := by
  ext x
  change (x + a) ^ (2 ^ k * d) + x ^ (2 ^ k * d) =
      iterateFrobenius K 2 k b ↔ (x + a) ^ d + x ^ d = b
  rw [difference_frobenius]
  exact (iterateFrobenius K 2 k).injective.eq_iff

theorem diffUnif_frobenius (n d k : ℕ) :
    OMA.S_oeis_a401119.diffUnif n (2 ^ k * d) =
      OMA.S_oeis_a401119.diffUnif n d := by
  have hsurj : Function.Surjective (iterateFrobenius (GaloisField 2 n) 2 k) :=
    Finite.injective_iff_surjective.mp
      (iterateFrobenius (GaloisField 2 n) 2 k).injective
  unfold OMA.S_oeis_a401119.diffUnif
  apply congrArg sSup
  ext m
  constructor
  · rintro ⟨a, ha, b, rfl⟩
    obtain ⟨c, rfl⟩ := hsurj b
    exact ⟨a, ha, c, congrArg Set.ncard (differenceFiber_frobenius d k a c)⟩
  · rintro ⟨a, ha, b, rfl⟩
    exact ⟨a, ha, iterateFrobenius (GaloisField 2 n) 2 k b,
      (congrArg Set.ncard (differenceFiber_frobenius d k a b)).symm⟩

theorem diffUnif_congr (n d e : ℕ)
    (h : ∀ x : GaloisField 2 n, x ^ d = x ^ e) :
    OMA.S_oeis_a401119.diffUnif n d = OMA.S_oeis_a401119.diffUnif n e := by
  unfold OMA.S_oeis_a401119.diffUnif
  simp_rw [h]

theorem galoisField_pow_mod (n d : ℕ) (hn : n ≠ 0) (hd : d ≠ 0)
    (hr : d % (2 ^ n - 1) ≠ 0) (x : GaloisField 2 n) :
    x ^ d = x ^ (d % (2 ^ n - 1)) := by
  classical
  let : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
  by_cases hx : x = 0
  · simp [hx, hd, hr]
  have hp : x ^ (2 ^ n - 1) = 1 := by
    simpa only [← Nat.card_eq_fintype_card, GaloisField.card 2 n hn] using
      (FiniteField.pow_card_sub_one_eq_one x hx)
  calc
    x ^ d = x ^ (d % (2 ^ n - 1) + (2 ^ n - 1) * (d / (2 ^ n - 1))) :=
      congrArg (fun e : ℕ => x ^ e) (Nat.mod_add_div d (2 ^ n - 1)).symm
    _ = x ^ (d % (2 ^ n - 1)) := by
      rw [pow_add, pow_mul, hp, one_pow, mul_one]

theorem diffUnif_mod (n d : ℕ) (hn : n ≠ 0) (hd : d ≠ 0)
    (hr : d % (2 ^ n - 1) ≠ 0) :
    OMA.S_oeis_a401119.diffUnif n d =
      OMA.S_oeis_a401119.diffUnif n (d % (2 ^ n - 1)) := by
  exact diffUnif_congr n d (d % (2 ^ n - 1)) (galoisField_pow_mod n d hn hd hr)

theorem diffUnif_shift_mod (n d k : ℕ) (hn : n ≠ 0) (hd : d ≠ 0)
    (hr : (2 ^ k * d) % (2 ^ n - 1) ≠ 0) :
    OMA.S_oeis_a401119.diffUnif n ((2 ^ k * d) % (2 ^ n - 1)) =
      OMA.S_oeis_a401119.diffUnif n d := by
  calc
    OMA.S_oeis_a401119.diffUnif n ((2 ^ k * d) % (2 ^ n - 1)) =
        OMA.S_oeis_a401119.diffUnif n (2 ^ k * d) :=
      (diffUnif_mod n (2 ^ k * d) hn
        (Nat.mul_ne_zero (pow_ne_zero k (by decide)) hd) hr).symm
    _ = OMA.S_oeis_a401119.diffUnif n d := diffUnif_frobenius n d k


def inversePowerFiberEquiv (d e : ℕ)
    (hinv : ∀ x : K, (x ^ d) ^ e = x)
    (hrev : ∀ x : K, (x ^ e) ^ d = x) (a b : K) :
    differenceFiber d a b ≃ differenceFiber e b a where
  toFun x := by
    refine ⟨(x : K) ^ d, ?_⟩
    change ((x : K) ^ d + b) ^ e + ((x : K) ^ d) ^ e = a
    have hs : (x : K) ^ d + b = ((x : K) + a) ^ d :=
      (add_comm _ _).trans (CharTwo.add_eq_iff_eq_add.mp x.property).symm
    rw [hs, hinv, hinv]
    rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  invFun y := by
    refine ⟨(y : K) ^ e, ?_⟩
    change ((y : K) ^ e + a) ^ d + ((y : K) ^ e) ^ d = b
    have hs : (y : K) ^ e + a = ((y : K) + b) ^ e :=
      (add_comm _ _).trans (CharTwo.add_eq_iff_eq_add.mp y.property).symm
    rw [hs, hrev, hrev]
    rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  left_inv := by
    intro x
    apply Subtype.ext
    exact hinv (x : K)
  right_inv := by
    intro y
    apply Subtype.ext
    exact hrev (y : K)

omit [CharP K 2] in
theorem power_injective_of_inverse (d e : ℕ)
    (hinv : ∀ x : K, (x ^ d) ^ e = x) :
    Function.Injective (fun x : K => x ^ d) := by
  intro x y h
  have hh := congrArg (fun z : K => z ^ e) h
  simpa only [hinv] using hh

theorem differenceFiber_zero_eq_empty_of_injective (d : ℕ)
    (hinj : Function.Injective (fun x : K => x ^ d)) (a : K) (ha : a ≠ 0) :
    differenceFiber d a 0 = ∅ := by
  ext x
  constructor
  · intro hx
    have heq : (x + a) ^ d = x ^ d := CharTwo.add_eq_zero.mp hx
    have hxa : x + a = x := hinj heq
    have ha0 : a = 0 := add_left_cancel (hxa.trans (add_zero x).symm)
    exact (ha ha0).elim
  · intro hx
    exact hx.elim

theorem ncard_differenceFiber_le_diffUnif (n d : ℕ) (a b : GaloisField 2 n)
    (ha : a ≠ 0) :
    (differenceFiber d a b).ncard ≤ OMA.S_oeis_a401119.diffUnif n d := by
  unfold OMA.S_oeis_a401119.diffUnif
  apply le_csSup
  · refine ⟨Nat.card (GaloisField 2 n), ?_⟩
    rintro m ⟨u, hu, v, rfl⟩
    exact Set.ncard_le_card _
  · exact ⟨a, ha, b, rfl⟩

theorem diffUnif_le_of_power_inverse (n d e : ℕ)
    (hinv : ∀ x : GaloisField 2 n, (x ^ d) ^ e = x)
    (hrev : ∀ x : GaloisField 2 n, (x ^ e) ^ d = x) :
    OMA.S_oeis_a401119.diffUnif n d ≤ OMA.S_oeis_a401119.diffUnif n e := by
  apply csSup_le
  · exact ⟨(differenceFiber d (1 : GaloisField 2 n) 0).ncard,
      1, one_ne_zero, 0, rfl⟩
  · rintro m ⟨a, ha, b, rfl⟩
    by_cases hb : b = 0
    · subst b
      change (differenceFiber d a 0).ncard ≤ _
      rw [differenceFiber_zero_eq_empty_of_injective d
        (power_injective_of_inverse d e hinv) a ha, Set.ncard_empty]
      exact Nat.zero_le _
    · calc
        (differenceFiber d a b).ncard = (differenceFiber e b a).ncard :=
          Set.ncard_congr' (inversePowerFiberEquiv d e hinv hrev a b)
        _ ≤ OMA.S_oeis_a401119.diffUnif n e :=
          ncard_differenceFiber_le_diffUnif n e b a hb

theorem diffUnif_eq_of_power_inverse (n d e : ℕ)
    (hinv : ∀ x : GaloisField 2 n, (x ^ d) ^ e = x)
    (hrev : ∀ x : GaloisField 2 n, (x ^ e) ^ d = x) :
    OMA.S_oeis_a401119.diffUnif n d = OMA.S_oeis_a401119.diffUnif n e :=
  le_antisymm (diffUnif_le_of_power_inverse n d e hinv hrev)
    (diffUnif_le_of_power_inverse n e d hrev hinv)

theorem power_comp_mod_inverse (n d e : ℕ) (hn : n ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (hde : (d * e) % (2 ^ n - 1) = 1)
    (x : GaloisField 2 n) :
    (x ^ d) ^ e = x := by
  calc
    (x ^ d) ^ e = x ^ (d * e) := (pow_mul x d e).symm
    _ = x ^ ((d * e) % (2 ^ n - 1)) :=
      galoisField_pow_mod n (d * e) hn (Nat.mul_ne_zero hd he) (by omega) x
    _ = x := by rw [hde, pow_one]

theorem diffUnif_eq_of_mod_inverse (n d e : ℕ) (hn : n ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (hde : (d * e) % (2 ^ n - 1) = 1) :
    OMA.S_oeis_a401119.diffUnif n d = OMA.S_oeis_a401119.diffUnif n e := by
  apply diffUnif_eq_of_power_inverse n d e
  · exact power_comp_mod_inverse n d e hn hd he hde
  · apply power_comp_mod_inverse n e d hn he hd
    simpa only [Nat.mul_comm e d] using hde

end

section

open scoped BigOperators
open Module Submodule

variable {K : Type*} [Field K]

def kasamiVectorStep (σ : K ≃+* K) (v : Fin 4 → K) : Fin 4 → K := fun i => σ (v i)

theorem kasami_vector_step_injective (σ : K ≃+* K) : Function.Injective (kasamiVectorStep σ) := by
  intro v w h
  exact funext fun i => σ.injective (congrFun h i)

theorem kasami_vector_step_smul (σ : K ≃+* K) (a : K) (v : Fin 4 → K) :
    kasamiVectorStep σ (a • v) = σ a • kasamiVectorStep σ v := by
  funext i
  exact map_mul σ a (v i)

theorem kasami_vector_step_add (σ : K ≃+* K) (v w : Fin 4 → K) :
    kasamiVectorStep σ (v + w) = kasamiVectorStep σ v + kasamiVectorStep σ w := by
  funext i
  exact map_add σ (v i) (w i)

theorem kasami_vector_step_dot (σ : K ≃+* K) (v w : Fin 4 → K) :
    dotProduct (kasamiVectorStep σ v) (kasamiVectorStep σ w) = σ (dotProduct v w) := by
  simp only [kasamiVectorStep, dotProduct, map_sum, map_mul]

theorem kasami_pair_span_dim (u v : Fin 4 → K) (hu : u ≠ 0)
    (hind : ∀ c : K, c • u ≠ v) : Module.finrank K (Submodule.span K ({u, v} : Set (Fin 4 → K))) = 2 := by
  have hli : LinearIndependent K ![v, u] := linearIndependent_fin2.mpr ⟨hu, hind⟩
  have hrange : Set.range ![v, u] = ({u, v} : Set (Fin 4 → K)) := by
    ext z
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl)
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
  have hd := finrank_span_eq_card hli
  rw [hrange, Fintype.card_fin] at hd
  exact hd

theorem kasami_four_dim_recurrence (a b c p q : Fin 4 → K)
    (ha : a ≠ 0) (hab : ∀ z : K, z • a ≠ b)
    (hp : p ≠ 0) (hpq : ∀ z : K, z • p ≠ q)
    (hpa : dotProduct p a = 0) (hqa : dotProduct q a = 0)
    (hpb : dotProduct p b = 0) (hqb : dotProduct q b = 0)
    (hpc : dotProduct p c = 0) (hqc : dotProduct q c = 0) :
    ∃ A B : K, A • a + B • b = c := by
  let F : LinearMap.BilinForm K (Fin 4 → K) := dotProductBilin K K
  have hF : F.Nondegenerate := by
    constructor
    · intro v hv
      funext i
      exact (dotProduct_single_one v i).symm.trans (hv (Pi.single i 1))
    · intro v hv
      funext i
      exact (single_one_dotProduct i v).symm.trans (hv (Pi.single i 1))
  let U := Submodule.span K ({a, b} : Set (Fin 4 → K))
  let W := Submodule.span K ({p, q} : Set (Fin 4 → K))
  have hmem (v : Fin 4 → K) (hpv : dotProduct p v = 0) (hqv : dotProduct q v = 0) :
      v ∈ F.orthogonal W := by
    intro w hw
    rcases Submodule.mem_span_pair.mp hw with ⟨r, s, rfl⟩
    change dotProduct (r • p + s • q) v = 0
    simp only [add_dotProduct, smul_dotProduct, hpv, hqv, smul_zero, zero_add]
  have hle : U ≤ F.orthogonal W := by
    apply Submodule.span_le.mpr
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact hmem _ hpa hqa
    · exact hmem _ hpb hqb
  have hu : Module.finrank K U = 2 := kasami_pair_span_dim a b ha hab
  have hw : Module.finrank K W = 2 := kasami_pair_span_dim p q hp hpq
  have hr := LinearMap.BilinForm.finrank_orthogonal hF W
  rw [Module.finrank_fin_fun, hw] at hr
  have heq : U = F.orthogonal W := Submodule.eq_of_le_of_finrank_le hle (by omega)
  have hc : c ∈ U := by rw [heq]; exact hmem c hpc hqc
  exact Submodule.mem_span_pair.mp hc

theorem kasami_four_coordinate_orthogonality (σ : K ≃+* K) (m : ℕ) (hm : Odd m)
    (hperiod : ∀ z : K, (σ : K → K)^[m] z = z) (x : Fin 4 → K)
    (h1 : ∑ i, x i * σ (x i) = 0)
    (h3 : ∑ i, x i * (σ : K → K)^[3] (x i) = 0) : ∑ i, x i * x i = 0 := by
  by_cases hx : x = 0
  · subst x
    simp
  let v (t : ℕ) : Fin 4 → K := fun i => (σ : K → K)^[t] (x i)
  have hs (t : ℕ) : v (t + 1) = kasamiVectorStep σ (v t) := by
    funext i
    exact Function.iterate_succ_apply' (σ : K → K) t (x i)
  have hnext (i j : ℕ) (h : dotProduct (v i) (v j) = 0) :
      dotProduct (v (i + 1)) (v (j + 1)) = 0 := by
    rw [hs i, hs j, kasami_vector_step_dot, h, map_zero]
  have h01 : dotProduct (v 0) (v 1) = 0 := h1
  have h03 : dotProduct (v 0) (v 3) = 0 := h3
  have h12 := hnext 0 1 h01
  have h23 := hnext 1 2 h12
  have h34 := hnext 2 3 h23
  have h14 := hnext 0 3 h03
  have hrec0 : ∃ A B : K, A • v 0 + B • v 2 = v 4 := by
    by_cases hd : ∃ z : K, z • v 0 = v 2
    · obtain ⟨z, hz⟩ := hd
      have h2 : σ z • v 1 = v 3 := by
        simpa only [kasami_vector_step_smul, ← hs] using congrArg (kasamiVectorStep σ) hz
      have h4 : σ (σ z) • v 2 = v 4 := by
        simpa only [kasami_vector_step_smul, ← hs] using congrArg (kasamiVectorStep σ) h2
      exact ⟨0, σ (σ z), by rw [zero_smul, zero_add, h4]⟩
    · have ha : v 0 ≠ 0 := hx
      have hp : v 1 ≠ 0 := by
        intro h
        apply hx
        funext i
        apply σ.injective
        have hzero : σ (x i) = 0 := congrFun h i
        exact hzero.trans (map_zero σ).symm
      have hpi (z : K) : z • v 1 ≠ v 3 := by
        intro h
        apply hd
        refine ⟨σ.symm z, kasami_vector_step_injective σ ?_⟩
        calc
          kasamiVectorStep σ (σ.symm z • v 0) = z • v 1 := by
            rw [kasami_vector_step_smul, σ.apply_symm_apply, ← hs]
          _ = v 3 := h
          _ = kasamiVectorStep σ (v 2) := hs 2
      exact kasami_four_dim_recurrence (v 0) (v 2) (v 4) (v 1) (v 3)
        ha (fun z h => hd ⟨z, h⟩) hp hpi
        ((dotProduct_comm _ _).trans h01) ((dotProduct_comm _ _).trans h03) h12
        ((dotProduct_comm _ _).trans h23) h14 h34
  have hrec (t : ℕ) : ∃ A B : K, A • v t + B • v (t + 2) = v (t + 4) := by
    induction t with
    | zero => exact hrec0
    | succ t ih =>
      obtain ⟨A, B, h⟩ := ih
      refine ⟨σ A, σ B, ?_⟩
      simpa only [kasami_vector_step_add, kasami_vector_step_smul, ← hs] using
        congrArg (kasamiVectorStep σ) h
  have hodd (j : ℕ) : dotProduct (v 0) (v (2 * j + 1)) = 0 ∧
      dotProduct (v 0) (v (2 * j + 3)) = 0 := by
    induction j with
    | zero => exact ⟨h01, h03⟩
    | succ j ih =>
      obtain ⟨A, B, hh⟩ := hrec (2 * j + 1)
      constructor
      · rw [show 2 * (j + 1) + 1 = 2 * j + 3 by omega]
        exact ih.2
      · rw [show 2 * (j + 1) + 3 = (2 * j + 1) + 4 by omega, ← hh,
          dotProduct_add, dotProduct_smul, dotProduct_smul, ih.1]
        have hprev : dotProduct (v 0) (v ((2 * j + 1) + 2)) = 0 := ih.2
        rw [hprev, smul_zero, smul_zero, zero_add]
  obtain ⟨j, hj⟩ := hm
  have hlast : dotProduct (v 0) (v m) = 0 := by
    rw [show m = 2 * j + 1 by omega]
    exact (hodd j).1
  have hv : v m = x := funext fun i => hperiod (x i)
  rw [hv] at hlast
  exact hlast

end

section

open scoped BigOperators

noncomputable def kasamiFrobenius (n k : ℕ) : GaloisField 2 n ≃+* GaloisField 2 n :=
  RingEquiv.ofBijective (iterateFrobenius (GaloisField 2 n) 2 k)
    ⟨(iterateFrobenius (GaloisField 2 n) 2 k).injective,
      Finite.injective_iff_surjective.mp (iterateFrobenius (GaloisField 2 n) 2 k).injective⟩

theorem kasami_frobenius_apply (n k : ℕ) (x : GaloisField 2 n) :
    kasamiFrobenius n k x = x ^ (2 ^ k) := by
  change iterateFrobenius (GaloisField 2 n) 2 k x = _
  rw [iterateFrobenius_def]

theorem kasami_frobenius_iterate (n k r : ℕ) (x : GaloisField 2 n) :
    (kasamiFrobenius n k : GaloisField 2 n → GaloisField 2 n)^[r] x =
      iterateFrobenius (GaloisField 2 n) 2 (k * r) x := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply, ih, Nat.mul_succ, iterateFrobenius_add_apply]
    simp only [kasami_frobenius_apply, iterateFrobenius_def]

theorem kasami_frobenius_iterate_pow (n k r : ℕ) (x : GaloisField 2 n) :
    (kasamiFrobenius n k : GaloisField 2 n → GaloisField 2 n)^[r] x =
      x ^ ((2 ^ k) ^ r) := by
  rw [kasami_frobenius_iterate, iterateFrobenius_def, pow_mul]

theorem kasami_frobenius_period {n k : ℕ} (hn : 2 ≤ n) (hg : Nat.gcd n k = 2)
    (x : GaloisField 2 n) :
    (kasamiFrobenius n k : GaloisField 2 n → GaloisField 2 n)^[n / 2] x = x := by
  classical
  let : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    simpa only [Nat.card_eq_fintype_card] using GaloisField.card 2 n (by omega)
  have hbase (z : GaloisField 2 n) : iterateFrobenius (GaloisField 2 n) 2 n z = z := by
    rw [iterateFrobenius_def, ← hcard]
    exact FiniteField.pow_card z
  have hmultiple (t : ℕ) : iterateFrobenius (GaloisField 2 n) 2 (n * t) x = x := by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.mul_succ, iterateFrobenius_add_apply, hbase, ih]
  have htwoN : 2 ∣ n := by simpa only [hg] using Nat.gcd_dvd_left n k
  have htwoK : 2 ∣ k := by simpa only [hg] using Nat.gcd_dvd_right n k
  obtain ⟨t, ht⟩ := htwoK
  have hdiv : 2 * (n / 2) = n := by omega
  have hkm : k * (n / 2) = n * t := by
    calc
      k * (n / 2) = (2 * t) * (n / 2) := by rw [ht]
      _ = (2 * (n / 2)) * t := by ring
      _ = n * t := by rw [hdiv]
  rw [kasami_frobenius_iterate, hkm, hmultiple]

theorem kasami_sum_four {K A : Type*} [AddCommMonoid A] (u v w z : K) (f : K → A) :
    (∑ i : Fin 4, f (![u, v, w, z] i)) = (f u + f v) + (f w + f z) := by
  simp [Fin.sum_univ_succ, add_assoc]

theorem kasami_four_powers {K : Type*} [Field K] [CharP K 2] (d : ℕ) (u v w z : K)
    (h : u ^ d + v ^ d = w ^ d + z ^ d) :
    (∑ i : Fin 4, (![u, v, w, z] i) ^ d) = 0 := by
  rw [kasami_sum_four u v w z (fun y => y ^ d)]
  exact CharTwo.add_eq_zero.mpr h

theorem kasami_pair_sum_rigidity {n k : ℕ} (hn : 2 ≤ n) (hg : Nat.gcd n k = 2)
    (ho : Odd (n / 2)) (u v w z : GaloisField 2 n)
    (hfirst : u ^ (2 ^ k + 1) + v ^ (2 ^ k + 1) =
      w ^ (2 ^ k + 1) + z ^ (2 ^ k + 1))
    (hthird : u ^ ((2 ^ k) ^ 3 + 1) + v ^ ((2 ^ k) ^ 3 + 1) =
      w ^ ((2 ^ k) ^ 3 + 1) + z ^ ((2 ^ k) ^ 3 + 1)) : u + v = w + z := by
  let x : Fin 4 → GaloisField 2 n := ![u, v, w, z]
  have h1 : (∑ i, x i * kasamiFrobenius n k (x i)) = 0 := by
    simpa only [x, kasami_frobenius_apply, ← pow_succ'] using
      kasami_four_powers (2 ^ k + 1) u v w z hfirst
  have h3 : (∑ i, x i *
      (kasamiFrobenius n k : GaloisField 2 n → GaloisField 2 n)^[3] (x i)) = 0 := by
    simpa only [x, kasami_frobenius_iterate_pow, ← pow_succ'] using
      kasami_four_powers ((2 ^ k) ^ 3 + 1) u v w z hthird
  have h0 := kasami_four_coordinate_orthogonality (kasamiFrobenius n k) (n / 2) ho
    (kasami_frobenius_period hn hg) x h1 h3
  have hsq : u * u + v * v = w * w + z * z := by
    apply CharTwo.add_eq_zero.mp
    exact (kasami_sum_four u v w z (fun y => y * y)).symm.trans h0
  apply (kasamiFrobenius n 1).injective
  rw [map_add, map_add]
  simpa only [kasami_frobenius_apply, pow_one, pow_two] using hsq

end

section

def fourDigitValue : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + 4 * fourDigitValue n (fun i => f (i+1))

def fourDigitMass : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + fourDigitMass n (fun i => f (i+1))

def fourDigitHistogram : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a::l, i => (if i=a then 1 else 0) + fourDigitHistogram l i

theorem four_digit_add (n : ℕ) (f g : ℕ → ℕ) :
    fourDigitValue n (fun i => f i + g i) = fourDigitValue n f + fourDigitValue n g ∧
    fourDigitMass n (fun i => f i + g i) = fourDigitMass n f + fourDigitMass n g := by
  induction n generalizing f g with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨hv,hm⟩ := ih (fun i => f (i+1)) (fun i => g (i+1))
    simp only [fourDigitValue, fourDigitMass]
    constructor
    · rw [hv]
      omega
    · rw [hm]
      omega

theorem four_digit_zero (n : ℕ) :
    fourDigitValue n (fun _ => 0) = 0 ∧ fourDigitMass n (fun _ => 0) = 0 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => simp only [fourDigitValue, fourDigitMass, ih.1, ih.2, Nat.mul_zero, Nat.zero_add, and_self]

theorem four_digit_unit {n a : ℕ} (ha : a < n) :
    fourDigitValue n (fun i => if i=a then 1 else 0) = 4^a ∧
    fourDigitMass n (fun i => if i=a then 1 else 0) = 1 := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    cases a with
    | zero =>
      simp only [fourDigitValue, fourDigitMass, if_true, Nat.succ_ne_zero, if_false,
        (four_digit_zero n).1, (four_digit_zero n).2, Nat.mul_zero, Nat.add_zero, pow_zero, and_self]
    | succ a =>
      obtain ⟨hv,hm⟩ := ih (by omega : a < n)
      simp only [fourDigitValue, fourDigitMass, Nat.zero_ne_add_one, if_false,
        Nat.add_right_cancel_iff, Nat.zero_add, hv, hm, pow_succ]
      exact ⟨Nat.mul_comm _ _, trivial⟩

theorem four_digit_histogram_value {n : ℕ} (l : List ℕ) (hb : ∀ a ∈ l, a < n) :
    fourDigitValue n (fourDigitHistogram l) = (l.map (fun a => 4^a)).sum ∧
    fourDigitMass n (fourDigitHistogram l) = l.length := by
  induction l with
  | nil => exact four_digit_zero n
  | cons a l ih =>
    obtain ⟨hi,hm⟩ := ih (fun b h => hb b (List.mem_cons_of_mem a h))
    obtain ⟨hu,hw⟩ := four_digit_unit (hb a List.mem_cons_self)
    obtain ⟨hc,hs⟩ := four_digit_add n (fun i => if i=a then 1 else 0) (fourDigitHistogram l)
    constructor
    · calc
        _ = fourDigitValue n (fun i => if i=a then 1 else 0) + fourDigitValue n (fourDigitHistogram l) := hc
        _ = 4^a + (l.map (fun j => 4^j)).sum := congrArg₂ Nat.add hu hi
        _ = _ := rfl
    · calc
        _ = fourDigitMass n (fun i => if i=a then 1 else 0) + fourDigitMass n (fourDigitHistogram l) := hs
        _ = 1 + l.length := congrArg₂ Nat.add hw hm
        _ = _ := Nat.add_comm _ _

theorem four_digit_bound (n : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 4) :
    fourDigitValue n f < 4^n ∧
    (fourDigitValue n f + 1 = 4^n → fourDigitMass n f = 3*n) := by
  induction n generalizing f with
  | zero => exact ⟨by change 0 < 1; decide, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨hb,hm⟩ := ih (fun i => f (i+1)) (fun i hi => hf (i+1) (by omega))
    have h0 := hf 0 (by omega)
    rw [fourDigitValue, fourDigitMass, pow_succ]
    constructor
    · omega
    · intro he
      have hd : fourDigitValue n (fun i => f (i+1)) + 1 = 4^n := by omega
      have hsum := hm hd
      omega

theorem four_digit_unique (n : ℕ) (f g : ℕ → ℕ) (hf : ∀ i < n, f i < 4)
    (hg : ∀ i < n, g i < 4) (he : fourDigitValue n f = fourDigitValue n g) :
    ∀ i < n, f i=g i := by
  induction n generalizing f g with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [fourDigitValue, fourDigitValue] at he
    have hf0 := hf 0 (by omega)
    have hg0 := hg 0 (by omega)
    have h0 : f 0 = g 0 := by omega
    have ht : fourDigitValue n (fun i => f (i+1)) = fourDigitValue n (fun i => g (i+1)) := by omega
    intro i hi
    cases i with
    | zero => exact h0
    | succ i =>
      exact ih (fun j => f (j+1)) (fun j => g (j+1)) (fun j hj => hf (j+1) (by omega))
        (fun j hj => hg (j+1) (by omega)) ht i (by omega)

theorem four_power_multiset_rigidity {m : ℕ} (xs ys : List ℕ)
    (hx : ∀ i ∈ xs, i < m) (hy : ∀ i ∈ ys, i < m)
    (hxc : ∀ i < m, fourDigitHistogram xs i < 4) (hyc : ∀ i < m, fourDigitHistogram ys i < 4)
    (hxl : xs.length < 3*m) (hyl : ys.length < 3*m)
    (he : Nat.ModEq (4^m-1) (xs.map (fun i => 4^i)).sum (ys.map (fun i => 4^i)).sum) :
    ∀ i < m, fourDigitHistogram xs i = fourDigitHistogram ys i := by
  obtain ⟨hxv,hxm⟩ := four_digit_histogram_value xs hx
  obtain ⟨hyv,hym⟩ := four_digit_histogram_value ys hy
  obtain ⟨hxb,hxe⟩ := four_digit_bound m _ hxc
  obtain ⟨hyb,hye⟩ := four_digit_bound m _ hyc
  have hxn : fourDigitValue m (fourDigitHistogram xs) + 1 ≠ 4^m := by
    intro h
    have hh := hxe h
    omega
  have hyn : fourDigitValue m (fourDigitHistogram ys) + 1 ≠ 4^m := by
    intro h
    have hh := hye h
    omega
  have hh := he.eq_of_lt_of_lt (by omega) (by omega)
  exact four_digit_unique m _ _ hxc hyc (hxv.trans (hh.trans hyv.symm))

end

section

theorem four_power_period (m : ℕ) : Nat.ModEq (4 ^ m - 1) (4 ^ m) 1 := by
  have hp : 0 < (4 : ℕ) ^ m := by positivity
  exact Nat.modEq_sub (by omega)

theorem four_power_mod_index (m i : ℕ) : Nat.ModEq (4 ^ m - 1) (4 ^ i) (4 ^ (i % m)) := by
  have hp : Nat.ModEq (4 ^ m - 1) (4 ^ (m * (i / m))) 1 := by
    simpa only [pow_mul, one_pow] using (four_power_period m).pow (i / m)
  have hs : (4 : ℕ) ^ i = 4 ^ (i % m) * 4 ^ (m * (i / m)) := by
    rw [← pow_add, Nat.mod_add_div]
  rw [hs]
  simpa only [mul_one] using hp.mul_left (4 ^ (i % m))

theorem four_power_cast_mod_index (m i : ℕ) :
    (4 : ZMod (4 ^ m - 1)) ^ (i % m) = (4 : ZMod (4 ^ m - 1)) ^ i := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (four_power_mod_index m i).symm

theorem four_index_cast_mod (m i : ℕ) : ((i % m : ℕ) : ZMod m) = (i : ZMod m) :=
  (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_modEq _ _)

theorem four_index_unit_small_ne_zero {m a d : ℕ} (ha : Nat.Coprime a m)
    (hd : 0 < d) (hdm : d < m) : (d : ZMod m) * (a : ZMod m) ≠ 0 := by
  intro h
  have hi := ZMod.coe_mul_inv_eq_one a ha
  have hz : (d : ZMod m) = 0 := by
    calc
      (d : ZMod m) = (d : ZMod m) * ((a : ZMod m) * (a : ZMod m)⁻¹) := by rw [hi, mul_one]
      _ = 0 := by rw [← mul_assoc, h, zero_mul]
  exact (Nat.not_le_of_lt hdm) (Nat.le_of_dvd hd ((ZMod.natCast_eq_zero_iff _ _).mp hz))

end

section

theorem kasami_gold_hist_lt_four {a b c d : ℕ} (hab : a ≠ b) (i : ℕ) :
    fourDigitHistogram [a, b, c, d] i < 4 := by
  simp only [fourDigitHistogram]
  split_ifs <;> omega

theorem kasami_gold_digit_contradiction {m a b s : ℕ} (hm : 5 ≤ m)
    (ha0 : 0 < a) (ha : a < m) (hcop : Nat.Coprime a m) (hb0 : 0 < b) (hb : b < m) (hs : s < m)
    (he : Nat.ModEq (4 ^ m - 1)
      (([0, (2 * a) % m, b, (2 * a + b) % m].map (fun i : ℕ => 4 ^ i)).sum)
      (([a, (a + b) % m, s, s].map (fun i : ℕ => 4 ^ i)).sum)) : False := by
  let p := (2 * a) % m
  let c := (a + b) % m
  let r := (2 * a + b) % m
  have hm0 : 0 < m := by omega
  have hp : p < m := Nat.mod_lt _ hm0
  have hc : c < m := Nat.mod_lt _ hm0
  have hr : r < m := Nat.mod_lt _ hm0
  have hpcast : (p : ZMod m) = 2 * (a : ZMod m) := by
    dsimp only [p]
    rw [four_index_cast_mod, Nat.cast_mul, Nat.cast_ofNat]
  have hccast : (c : ZMod m) = (a : ZMod m) + (b : ZMod m) := by
    dsimp only [c]
    rw [four_index_cast_mod, Nat.cast_add]
  have hrcast : (r : ZMod m) = 2 * (a : ZMod m) + (b : ZMod m) := by
    dsimp only [r]
    rw [four_index_cast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have hA : (a : ZMod m) ≠ 0 := by
    intro h
    exact (Nat.not_le_of_lt ha) (Nat.le_of_dvd ha0 ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have hB : (b : ZMod m) ≠ 0 := by
    intro h
    exact (Nat.not_le_of_lt hb) (Nat.le_of_dvd hb0 ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have htwo : 2 * (a : ZMod m) ≠ 0 :=
    four_index_unit_small_ne_zero (d := 2) hcop (by decide) (Nat.lt_of_lt_of_le (by decide : 2 < 5) hm)
  have hthree : 3 * (a : ZMod m) ≠ 0 :=
    four_index_unit_small_ne_zero (d := 3) hcop (by decide) (Nat.lt_of_lt_of_le (by decide : 3 < 5) hm)
  have hp0 : p ≠ 0 := by
    intro h
    apply htwo
    rw [← hpcast, h, Nat.cast_zero]
  have hac : a ≠ c := by
    intro h
    apply hB
    have hh : (a : ZMod m) = (c : ZMod m) := congrArg (fun x : ℕ => (x : ZMod m)) h
    rw [hccast] at hh
    linear_combination -hh
  have hrp : r ≠ p := by
    intro h
    apply hB
    have hh : (r : ZMod m) = (p : ZMod m) := congrArg (fun x : ℕ => (x : ZMod m)) h
    rw [hrcast, hpcast] at hh
    linear_combination hh
  have hrb : r ≠ b := by
    intro h
    apply htwo
    have hh : (r : ZMod m) = (b : ZMod m) := congrArg (fun x : ℕ => (x : ZMod m)) h
    rw [hrcast] at hh
    linear_combination hh
  have hx : ∀ i ∈ [0, p, b, r], i < m := by
    intro i h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> omega
  have hy : ∀ i ∈ [a, c, s, s], i < m := by
    intro i h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> omega
  have hh := four_power_multiset_rigidity [0, p, b, r] [a, c, s, s] hx hy
    (fun i _ => kasami_gold_hist_lt_four (Ne.symm hp0) i)
    (fun i _ => kasami_gold_hist_lt_four hac i)
    (by change 4 < 3 * m; omega) (by change 4 < 3 * m; omega) he
  by_cases hc0 : c = 0
  · have hneg : (a : ZMod m) + (b : ZMod m) = 0 := by rw [← hccast, hc0, Nat.cast_zero]
    have hpb : p ≠ b := by
      intro h
      apply hthree
      have h' : (p : ZMod m) = (b : ZMod m) := congrArg (fun x : ℕ => (x : ZMod m)) h
      rw [hpcast] at h'
      linear_combination h' + hneg
    have hr0 : r ≠ 0 := by
      intro h
      apply hA
      have h' : 2 * (a : ZMod m) + (b : ZMod m) = 0 := by rw [← hrcast, h, Nat.cast_zero]
      linear_combination h' - hneg
    have hfreq := hh s hs
    simp only [fourDigitHistogram] at hfreq
    split_ifs at hfreq <;> omega
  · have hz := hh 0 hm0
    simp only [fourDigitHistogram] at hz
    have hs0 : s = 0 := by
      by_contra! hn
      split_ifs at hz <;> omega
    have hr0 : r = 0 := by
      by_contra! hn
      split_ifs at hz <;> omega
    have hpa : p ≠ a := by
      intro h
      apply hA
      have h' : (p : ZMod m) = (a : ZMod m) := congrArg (fun x : ℕ => (x : ZMod m)) h
      rw [hpcast] at h'
      linear_combination h'
    have hpc : p ≠ c := by
      intro h
      apply hthree
      have h' : (p : ZMod m) = (c : ZMod m) := congrArg (fun x : ℕ => (x : ZMod m)) h
      rw [hpcast, hccast] at h'
      have hrz : 2 * (a : ZMod m) + (b : ZMod m) = 0 := by rw [← hrcast, hr0, Nat.cast_zero]
      linear_combination h' + hrz
    have hfreq := hh p hp
    simp only [fourDigitHistogram] at hfreq
    split_ifs at hfreq <;> omega

theorem kasami_gold_product_not_four_power {m a b : ℕ} (hm : 5 ≤ m)
    (ha0 : 0 < a) (ha : a < m) (hcop : Nat.Coprime a m) (hb0 : 0 < b) (hb : b < m) (t : ℕ) :
    ¬ Nat.ModEq (4 ^ m - 1) ((4 ^ (2 * a) - 4 ^ a + 1) * (4 ^ b + 1)) (2 ^ t) := by
  intro h
  let d : ℕ := 4 ^ (2 * a) - 4 ^ a + 1
  have hle : 4 ^ a ≤ 4 ^ (2 * a) := Nat.pow_le_pow_right (by decide : 0 < 4) (by omega)
  have hd : d + 4 ^ a = 4 ^ (2 * a) + 1 := by dsimp only [d]; omega
  have hfour (i : ℕ) : Nat.ModEq 3 (4 ^ i) 1 := by
    simpa only [one_pow] using (show Nat.ModEq 3 4 1 by decide).pow i
  have hd3 : Nat.ModEq 3 d 1 := by
    apply (hfour a).add_right_cancel
    rw [hd]
    exact (hfour (2 * a)).add_right 1
  have hg3 : Nat.ModEq 3 (4 ^ b + 1) 2 := (hfour b).add_right 1
  have hprod : Nat.ModEq 3 (d * (4 ^ b + 1)) 2 := by
    simpa only [one_mul] using hd3.mul hg3
  have ht3 : Nat.ModEq 3 (2 ^ t) 2 := (h.of_dvd (hfour m).symm.dvd').symm.trans hprod
  have htodd : t % 2 ≠ 0 := by
    intro ht
    have hte : 2 ^ t = 4 ^ (t / 2) := by
      calc
        2 ^ t = 2 ^ (2 * (t / 2)) := congrArg (fun i : ℕ => 2 ^ i) (by omega)
        _ = 4 ^ (t / 2) := by norm_num [pow_mul]
    rw [hte] at ht3
    exact (by decide : ¬ Nat.ModEq 3 1 2) ((hfour (t / 2)).symm.trans ht3)
  have hto : 2 ^ t = 2 * 4 ^ (t / 2) := by
    calc
      2 ^ t = 2 ^ (2 * (t / 2) + 1) := congrArg (fun i : ℕ => 2 ^ i) (by omega)
      _ = 2 * 4 ^ (t / 2) := by simp [pow_succ, pow_mul, Nat.mul_comm]
  let R := ZMod (4 ^ m - 1)
  let A : R := 4 ^ a
  let B : R := 4 ^ b
  have hpow : (4 : R) ^ (2 * a) = A ^ 2 := by rw [show 2 * a = a * 2 by omega, pow_mul]
  have hdz : (d : R) + A = A ^ 2 + 1 := by
    have hh := congrArg (fun i : ℕ => (i : R)) hd
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hpow] using hh
  have hpz : (d : R) * (B + 1) = 2 * (4 : R) ^ (t / 2) := by
    change Nat.ModEq (4 ^ m - 1) (d * (4 ^ b + 1)) (2 ^ t) at h
    rw [hto] at h
    have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hh
  apply kasami_gold_digit_contradiction hm ha0 ha hcop hb0 hb (Nat.mod_lt (t / 2) (by omega))
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.cast_add, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one, pow_zero, four_power_cast_mod_index, add_zero]
  rw [pow_add (4 : R) (2 * a) b, pow_add (4 : R) a b, hpow]
  change 1 + (A ^ 2 + (B + A ^ 2 * B)) = A + (A * B + ((4 : R) ^ (t / 2) + (4 : R) ^ (t / 2)))
  linear_combination hpz - (B + 1) * hdz

end

end MathFleet.W23.A401119
