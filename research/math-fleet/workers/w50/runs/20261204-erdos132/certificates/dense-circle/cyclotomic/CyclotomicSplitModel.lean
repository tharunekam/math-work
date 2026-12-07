import Mathlib

namespace Erdos132.CyclotomicSplitModel

open Polynomial

abbrev Coeff (t : ℕ) := AdjoinRoot (cyclotomic t ℤ)

variable {t : ℕ} {K L : Type*} [Field K] [Field L]

theorem eval_zero (ht : 0 < t) {z : K} (hz : IsPrimitiveRoot z t) :
    (cyclotomic t ℤ).eval₂ (algebraMap ℤ K) z = 0 := by
  simpa [eval₂_eq_eval_map, IsRoot.def] using hz.isRoot_cyclotomic ht

/-- Evaluation of the same integral cyclotomic ring at either root. -/
noncomputable def specialize (ht : 0 < t) {z : K} (hz : IsPrimitiveRoot z t) :
    Coeff t →+* K :=
  AdjoinRoot.lift (algebraMap ℤ K) z (eval_zero ht hz)

@[simp] theorem specialize_root (ht : 0 < t) {z : K} (hz : IsPrimitiveRoot z t) :
    specialize ht hz (AdjoinRoot.root (cyclotomic t ℤ)) = z :=
  AdjoinRoot.lift_root _

/-- Only the characteristic-zero specialization is required to be injective. -/
theorem faithful [CharZero K] (ht : 0 < t) {z : K} (hz : IsPrimitiveRoot z t) :
    Function.Injective (specialize ht hz) := by
  intro x y eqxy
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective (g := cyclotomic t ℤ) x
  obtain ⟨q,rfl⟩ := AdjoinRoot.mk_surjective (g := cyclotomic t ℤ) y
  apply AdjoinRoot.mk_eq_mk.mpr
  rw [cyclotomic_eq_minpoly hz ht]
  apply minpoly.isIntegrallyClosed_dvd (hz.isIntegral ht)
  rw [map_sub, sub_eq_zero]
  simpa only [specialize, AdjoinRoot.lift_mk, aeval_def] using eqxy

theorem root_pow [CharZero K] (ht : 0 < t) {z : K} (hz : IsPrimitiveRoot z t) :
    (AdjoinRoot.root (cyclotomic t ℤ)) ^ t = 1 := by
  apply faithful ht hz
  rw [map_pow, map_one, specialize_root, hz.pow_eq_one]

/-- A single integral unit supplies all vertices in both fields. -/
noncomputable def generator [CharZero K] (ht : 0 < t) {z : K} (hz : IsPrimitiveRoot z t) :
    (Coeff t)ˣ where
  val := AdjoinRoot.root (cyclotomic t ℤ)
  inv := AdjoinRoot.root (cyclotomic t ℤ) ^ (t-1)
  val_inv := by rw [←pow_succ', Nat.sub_one_add_one ht.ne', root_pow ht hz]
  inv_val := by rw [←pow_succ, Nat.sub_one_add_one ht.ne', root_pow ht hz]

noncomputable def vertex [CharZero K] (ht : 0 < t) {z : K} (hz : IsPrimitiveRoot z t)
    (i : Fin t) : (Coeff t)ˣ := (generator ht hz) ^ i.val

@[simp] theorem map_vertex [CharZero K] (ht : 0 < t) {z : K} (hz : IsPrimitiveRoot z t)
    {g : L} (hg : IsPrimitiveRoot g t) (i : Fin t) :
    specialize ht hg (vertex ht hz i : Coeff t) = g ^ i.val := by
  change specialize ht hg (AdjoinRoot.root (cyclotomic t ℤ) ^ i.val) = _
  rw [map_pow, specialize_root]

theorem vertices_distinct [CharZero K] (ht : 0 < t) {z : K} (hz : IsPrimitiveRoot z t)
    {g : L} (hg : IsPrimitiveRoot g t) :
    Function.Injective (fun i : Fin t => specialize ht hg (vertex ht hz i : Coeff t)) := by
  intro i j eqij
  simp only [map_vertex] at eqij
  exact Fin.ext (hg.pow_inj i.isLt j.isLt eqij)

/-- Both maps and the common units are explicitly specialized to the
ordinary complex polygon and its split good-prime image. -/
theorem split_prime_model {p : ℕ} [Fact p.Prime] (ht : 0 < t)
    {z : ℂ} (hz : IsPrimitiveRoot z t) {g : ZMod p} (hg : IsPrimitiveRoot g t) :
    ∃ (i : Coeff t →+* ℂ) (j : Coeff t →+* ZMod p) (u : Fin t → (Coeff t)ˣ),
      Function.Injective i ∧
      (∀ a, i (u a : Coeff t) = z ^ a.val ∧ j (u a : Coeff t) = g ^ a.val) ∧
      Function.Injective (fun a => j (u a : Coeff t)) :=
  ⟨specialize ht hz, specialize ht hg, vertex ht hz, faithful ht hz,
    fun a => ⟨map_vertex ht hz hz a, map_vertex ht hz hg a⟩,
    vertices_distinct ht hz hg⟩

#print axioms Erdos132.CyclotomicSplitModel.faithful
#print axioms Erdos132.CyclotomicSplitModel.root_pow
#print axioms Erdos132.CyclotomicSplitModel.map_vertex
#print axioms Erdos132.CyclotomicSplitModel.vertices_distinct
#print axioms Erdos132.CyclotomicSplitModel.split_prime_model

end Erdos132.CyclotomicSplitModel
