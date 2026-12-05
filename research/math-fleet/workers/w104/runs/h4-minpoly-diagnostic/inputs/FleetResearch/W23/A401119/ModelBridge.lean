import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.FiberScaling
import FleetResearch.W23.A401119.Subfield
import Mathlib

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

noncomputable def modelDiffUnif (K : Type*) [Field K] (d : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ a : K, a ≠ 0 ∧ ∃ b : K, m = (differenceFiber d a b).ncard}

theorem differenceFiber_equiv_ncard {K L : Type*} [Field K] [Field L] [Finite K] [Finite L]
    (e : K ≃+* L) (d : ℕ) (a b : K) :
    (differenceFiber d a b).ncard = (differenceFiber d (e a) (e b)).ncard := by
  apply Set.ncard_congr'
  refine { toFun := fun x => ⟨e x.val, ?_⟩
           invFun := fun y => ⟨e.symm y.val, ?_⟩
           left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
           right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val) }
  · change (e x.val + e a)^d + (e x.val)^d = e b
    have hx : (x.val+a)^d+x.val^d=b := x.property
    simpa only [map_add,map_pow] using congrArg e hx
  · change (e.symm y.val + a)^d + (e.symm y.val)^d = b
    apply e.injective
    simp only [map_add,map_pow,RingEquiv.apply_symm_apply]
    exact y.property

theorem modelDiffUnif_equiv {K L : Type*} [Field K] [Field L] [Finite K] [Finite L]
    (e : K ≃+* L) (d : ℕ) :
    modelDiffUnif K d = modelDiffUnif L d := by
  unfold modelDiffUnif
  apply congrArg sSup
  ext m
  constructor
  · rintro ⟨a, ha, b, rfl⟩
    exact ⟨e a, (map_ne_zero e).mpr ha, e b, differenceFiber_equiv_ncard e d a b⟩
  · rintro ⟨a, ha, b, rfl⟩
    exact ⟨e.symm a, (map_ne_zero e.symm).mpr ha, e.symm b,
      differenceFiber_equiv_ncard e.symm d a b⟩

theorem modelDiffUnif_eq_canonical {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    (n d : ℕ) (hcard : Nat.card K = 2 ^ n) :
    modelDiffUnif K d = diffUnif n d := by
  let e := GaloisField.algEquivGaloisField 2 n hcard
  exact modelDiffUnif_equiv e.toRingEquiv d

theorem witness_range_le_fiber {K : Type*} [Field K] [Finite K] {r : ℕ}
    (d : ℕ) (a b : K) (x : Fin r → K) (hinj : Function.Injective x)
    (hx : ∀ i, (x i + a) ^ d + x i ^ d = b) :
    r ≤ (differenceFiber d a b).ncard := by
  have hsub : Set.range x ⊆ differenceFiber d a b := by
    rintro y ⟨i, rfl⟩
    exact hx i
  have h := Set.ncard_le_ncard hsub
  simpa only [Set.ncard_range_of_injective hinj, Nat.card_fin] using h

theorem model_witness_le_diffUnif {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {n r : ℕ} (hcard : Nat.card K = 2 ^ n) (d : ℕ) (a b : K) (ha : a ≠ 0)
    (x : Fin r → K) (hinj : Function.Injective x)
    (hx : ∀ i, (x i + a) ^ d + x i ^ d = b) :
    r ≤ diffUnif n d := by
  let e := GaloisField.algEquivGaloisField 2 n hcard
  calc
    r ≤ (differenceFiber d a b).ncard := witness_range_le_fiber d a b x hinj hx
    _ = (differenceFiber d (e a) (e b)).ncard := differenceFiber_equiv_ncard e.toRingEquiv d a b
    _ ≤ diffUnif n d := ncard_differenceFiber_le_diffUnif n d (e a) (e b) ((map_ne_zero e).mpr ha)

theorem model_six_point_exclusion {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {n : ℕ} (hcard : Nat.card K = 2 ^ n) (d : ℕ) (b : K)
    (x : Fin 6 → K) (hinj : Function.Injective x)
    (hx : ∀ i, (x i + 1) ^ d + x i ^ d = b) :
    diffUnif n d ≠ 4 := by
  have h := model_witness_le_diffUnif hcard d 1 b one_ne_zero x hinj hx
  omega

theorem model_normalized_upper_bound {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {n d c : ℕ} (hcard : Nat.card K = 2 ^ n)
    (hupper : ∀ b : K, (differenceFiber d 1 b).ncard ≤ c) :
    diffUnif n d ≤ c := by
  let e := GaloisField.algEquivGaloisField 2 n hcard
  rw [diffUnif_eq_normalized]
  apply csSup_le
  · exact ⟨(differenceFiber d (1 : GaloisField 2 n) 0).ncard, 0, rfl⟩
  · rintro m ⟨b, rfl⟩
    obtain ⟨v, rfl⟩ := e.surjective b
    change (differenceFiber d 1 (e v)).ncard ≤ c
    have hp := differenceFiber_equiv_ncard e.toRingEquiv d (1 : K) v
    change (differenceFiber d (1 : K) v).ncard = (differenceFiber d (e 1) (e v)).ncard at hp
    rw [map_one] at hp
    exact hp.symm.le.trans (hupper v)

end MathFleet.W23.A401119
