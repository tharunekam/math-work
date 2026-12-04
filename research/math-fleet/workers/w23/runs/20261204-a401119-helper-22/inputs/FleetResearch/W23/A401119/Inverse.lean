import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.FiberScaling
import FleetResearch.W23.A401119.Orbit
import Mathlib

namespace MathFleet.W23.A401119

section

/- The canonical target is oeis-a401119, attributed there to @max-otc.
This module proves only the inverse-exponent baseline, not the classification. -/

theorem three_dvd_mersenne_of_even {n : ℕ} (hn : Even n) :
    3 ∣ 2 ^ n - 1 := by
  apply Nat.dvd_of_mod_eq_zero
  have hmod : n % 2 = 0 := Nat.even_iff.mp hn
  have h := Nat.pow_sub_one_mod_pow_sub_one 2 2 n
  norm_num [hmod] at h
  exact h

theorem inverse_power {n : ℕ} (hn : 2 ≤ n) (x : GaloisField 2 n) :
    x ^ (2 ^ n - 2) = x⁻¹ := by
  classical
  let : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  have hfour : 4 ≤ 2 ^ n := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  have hpos : 2 ^ n - 2 ≠ 0 := by omega
  by_cases hx : x = 0
  · rw [hx, zero_pow hpos, inv_zero]
  have hcard : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    simpa only [Nat.card_eq_fintype_card] using
      (GaloisField.card 2 n (by omega : n ≠ 0))
  have hpow : x ^ (2 ^ n - 1) = 1 := by
    simpa only [hcard] using FiniteField.pow_card_sub_one_eq_one x hx
  have hsucc : (2 ^ n - 2) + 1 = 2 ^ n - 1 := by omega
  have hmul : x ^ (2 ^ n - 2) * x = 1 := by
    rw [← pow_succ, hsucc]
    exact hpow
  calc
    x ^ (2 ^ n - 2) = (x ^ (2 ^ n - 2) * x) * x⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ hx, mul_one]
    _ = x⁻¹ := by rw [hmul, one_mul]

variable {K : Type*} [Field K] [CharP K 2]

theorem add_one_ne_zero_of_ne_one {x : K} (hx : x ≠ 1) :
    x + 1 ≠ 0 := by
  intro h
  exact hx (CharTwo.add_eq_zero.mp h)

theorem inverse_derivative_eq {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    (x + 1)⁻¹ + x⁻¹ = (x * (x + 1))⁻¹ := by
  have hxplus : x + 1 ≠ 0 := add_one_ne_zero_of_ne_one hx1
  have hp : x * (x + 1) ≠ 0 := mul_ne_zero hx0 hxplus
  have hmul : ((x + 1)⁻¹ + x⁻¹) * (x * (x + 1)) = 1 := by
    calc
      _ = ((x + 1)⁻¹ * (x + 1)) * x + (x⁻¹ * x) * (x + 1) := by ring
      _ = x + (x + 1) := by rw [inv_mul_cancel₀ hxplus, inv_mul_cancel₀ hx0]; ring
      _ = 1 := by rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  calc
    (x + 1)⁻¹ + x⁻¹ =
        (((x + 1)⁻¹ + x⁻¹) * (x * (x + 1))) * (x * (x + 1))⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ hp, mul_one]
    _ = (x * (x + 1))⁻¹ := by rw [hmul, one_mul]

theorem inverse_derivative_same_pair {x z : K}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (h : (x + 1)⁻¹ + x⁻¹ = (z + 1)⁻¹ + z⁻¹) :
    x = z ∨ x = z + 1 := by
  rw [inverse_derivative_eq hx0 hx1, inverse_derivative_eq hz0 hz1] at h
  have hprod : x * (x + 1) = z * (z + 1) := by
    have hi := congrArg (fun y : K => y⁻¹) h
    simpa only [inv_inv] using hi
  have hfactor : (x - z) * (x + z + 1) = 0 := by
    calc
      _ = x * (x + 1) - z * (z + 1) := by ring
      _ = 0 := sub_eq_zero.mpr hprod
  rcases mul_eq_zero.mp hfactor with hleft | hright
  · exact Or.inl (sub_eq_zero.mp hleft)
  · apply Or.inr
    exact CharTwo.add_eq_zero.mp (by simpa only [add_assoc] using hright)

theorem inverse_fiber_ncard_le (b : K) :
    Set.ncard {x : K | (x + 1)⁻¹ + x⁻¹ = b} ≤ 4 := by
  classical
  by_cases hz : ∃ z : K, z ≠ 0 ∧ z ≠ 1 ∧ (z + 1)⁻¹ + z⁻¹ = b
  · obtain ⟨z, hz0, hz1, hzb⟩ := hz
    have hsub : {x : K | (x + 1)⁻¹ + x⁻¹ = b} ⊆ ({0, 1, z, z + 1} : Set K) := by
      intro x hx
      by_cases hx0 : x = 0
      · simp [hx0]
      by_cases hx1 : x = 1
      · simp [hx1]
      have hpair := inverse_derivative_same_pair hx0 hx1 hz0 hz1 (hx.trans hzb.symm)
      rcases hpair with rfl | rfl <;> simp
    have h0 := Set.ncard_insert_le (0 : K) ({1, z, z + 1} : Set K)
    have h1 := Set.ncard_insert_le (1 : K) ({z, z + 1} : Set K)
    have h2 := Set.ncard_insert_le z ({z + 1} : Set K)
    simp only [Set.ncard_singleton] at h2
    exact (Set.ncard_le_ncard hsub).trans (by omega)
  · have hsub : {x : K | (x + 1)⁻¹ + x⁻¹ = b} ⊆ ({0, 1} : Set K) := by
      intro x hx
      by_cases hx0 : x = 0
      · simp [hx0]
      by_cases hx1 : x = 1
      · simp [hx1]
      exact (hz ⟨x, hx0, hx1, hx⟩).elim
    calc
      _ ≤ ({0, 1} : Set K).ncard := Set.ncard_le_ncard hsub
      _ = 2 := Set.ncard_pair zero_ne_one
      _ ≤ 4 := by decide

theorem inverse_fiber_one_ncard_eq_four_of_cube_root [Finite K] {z : K}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz3 : z ^ 3 = 1) :
    Set.ncard {x : K | (x + 1)⁻¹ + x⁻¹ = 1} = 4 := by
  classical
  have hquad : z ^ 2 + z + 1 = 0 := by
    have hfactor : (z - 1) * (z ^ 2 + z + 1) = 0 := by
      calc
        _ = z ^ 3 - 1 := by ring
        _ = 0 := by rw [hz3, sub_self]
    exact (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hz1)
  have hprod : z * (z + 1) = 1 := by
    calc
      _ = z ^ 2 + z := by ring
      _ = 1 := CharTwo.add_eq_zero.mp hquad
  have hDz : (z + 1)⁻¹ + z⁻¹ = 1 := by
    rw [inverse_derivative_eq hz0 hz1, hprod, inv_one]
  have hDplus : ((z + 1) + 1)⁻¹ + (z + 1)⁻¹ = 1 := by
    rw [CharTwo.add_cancel_right, add_comm]
    exact hDz
  have hzplus0 : z + 1 ≠ 0 := add_one_ne_zero_of_ne_one hz1
  have hzplus1 : z + 1 ≠ 1 := by
    intro h
    apply hz0
    exact add_right_cancel (h.trans (zero_add (1 : K)).symm)
  have hzplusz : z ≠ z + 1 := by
    intro h
    have hh : (0 : K) = 1 := add_left_cancel ((add_zero z).trans h)
    exact zero_ne_one hh
  have hcard : ({0, 1, z, z + 1} : Set K).ncard = 4 := by
    have h0 : (0 : K) ∉ ({1, z, z + 1} : Set K) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨zero_ne_one, hz0.symm, hzplus0.symm⟩
    have h1 : (1 : K) ∉ ({z, z + 1} : Set K) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hz1.symm, hzplus1.symm⟩
    rw [Set.ncard_insert_of_notMem h0, Set.ncard_insert_of_notMem h1,
      Set.ncard_pair hzplusz]
  have hsub : ({0, 1, z, z + 1} : Set K) ⊆
      {x : K | (x + 1)⁻¹ + x⁻¹ = 1} := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · simp
    · simp [CharTwo.add_self_eq_zero]
    · exact hDz
    · exact hDplus
  apply le_antisymm (inverse_fiber_ncard_le 1)
  rw [← hcard]
  exact Set.ncard_le_ncard hsub

theorem exists_nontrivial_cube_root {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    ∃ z : GaloisField 2 n, z ≠ 0 ∧ z ≠ 1 ∧ z ^ 3 = 1 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hdiv : 3 ∣ Nat.card (GaloisField 2 n)ˣ := by
    rw [Nat.card_units, GaloisField.card 2 n (by omega : n ≠ 0)]
    exact three_dvd_mersenne_of_even heven
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := (GaloisField 2 n)ˣ) 3 hdiv
  refine ⟨(u : GaloisField 2 n), u.ne_zero, ?_, ?_⟩
  · intro h
    have hu1 : u = 1 := Units.ext h
    simp [hu1] at hu
  · have hu3 : u ^ 3 = 1 := by rw [← hu, pow_orderOf_eq_one]
    have h := congrArg (fun v : (GaloisField 2 n)ˣ => (v : GaloisField 2 n)) hu3
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using h

theorem inverse_power_fiber_ncard_le {n : ℕ} (hn : 2 ≤ n) (b : GaloisField 2 n) :
    Set.ncard {x : GaloisField 2 n | (x + 1) ^ (2 ^ n - 2) + x ^ (2 ^ n - 2) = b} ≤ 4 := by
  simp_rw [inverse_power hn]
  exact inverse_fiber_ncard_le b

theorem inverse_power_fiber_one_ncard {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    Set.ncard {x : GaloisField 2 n | (x + 1) ^ (2 ^ n - 2) + x ^ (2 ^ n - 2) = 1} = 4 := by
  simp_rw [inverse_power hn]
  obtain ⟨z, hz0, hz1, hz3⟩ := exists_nontrivial_cube_root hn heven
  exact inverse_fiber_one_ncard_eq_four_of_cube_root hz0 hz1 hz3

theorem diffUnif_inverse {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    OMA.S_oeis_a401119.diffUnif n (2 ^ n - 2) = 4 := by
  rw [diffUnif_eq_normalized]
  apply le_antisymm
  · apply csSup_le
    · exact ⟨Set.ncard {x : GaloisField 2 n |
        (x + 1) ^ (2 ^ n - 2) + x ^ (2 ^ n - 2) = 0}, 0, rfl⟩
    · rintro m ⟨b, rfl⟩
      exact inverse_power_fiber_ncard_le hn b
  · apply le_csSup
    · refine ⟨4, ?_⟩
      rintro m ⟨b, rfl⟩
      exact inverse_power_fiber_ncard_le hn b
    · exact ⟨1, (inverse_power_fiber_one_ncard hn heven).symm⟩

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

end MathFleet.W23.A401119
