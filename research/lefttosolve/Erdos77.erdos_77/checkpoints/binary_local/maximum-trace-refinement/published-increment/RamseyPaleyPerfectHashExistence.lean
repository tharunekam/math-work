import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import RamseyPaleyPerfectHash

namespace Erdos77PaleyPerfectHash

open Finset
open scoped BigOperators

private def badFive : Finset (Fin 5 → Fin 5) :=
  univ.filter (fun c => ¬ Function.Surjective c)

private theorem badFive_card : badFive.card = 3005 := by
  classical
  let onto := fun f : Fin 5 → Fin 5 => Function.Surjective f
  let e : {f : Fin 5 → Fin 5 // onto f} ≃ Equiv.Perm (Fin 5) :=
    { toFun := fun f => Equiv.ofBijective f.val ⟨Finite.injective_iff_surjective.mpr f.property, f.property⟩
      invFun := fun f => ⟨f,f.surjective⟩
      left_inv := fun _ => rfl
      right_inv := fun f => Equiv.ext (fun _ => rfl) }
  have good : ((univ : Finset (Fin 5 → Fin 5)).filter onto).card = 120 := by
    rw [← Fintype.card_subtype]
    calc
      _ = Fintype.card (Equiv.Perm (Fin 5)) := Fintype.card_congr e
      _ = 120 := by rw [Fintype.card_perm, Fintype.card_fin]; decide
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin 5 → Fin 5))) onto
  change ((univ : Finset (Fin 5 → Fin 5)).filter onto).card + badFive.card =
    (univ : Finset (Fin 5 → Fin 5)).card at h
  rw [good] at h
  have hc : (univ : Finset (Fin 5 → Fin 5)).card = 3125 := by simp
  omega

private noncomputable def bad {m : ℕ} (g : Fin 5 ↪ Fin m) : Finset (Fin m → Fin 5) :=
  univ.filter (fun c => ¬ Function.Surjective (fun i => c (g i)))

/-- The restriction to any five specified distinct arguments is uniform.
Exactly 601 of every 625 equally weighted columns miss a symbol. -/
theorem column_count {m : ℕ} (g : Fin 5 ↪ Fin m) :
    (bad g).card * 625 = 601 * 5^m := by
  classical
  let C := {x : Fin m // x ∉ Set.range g}
  let e : Fin 5 ⊕ C ≃ Fin m :=
    ((Equiv.ofInjective g g.injective).sumCongr (Equiv.refl C)).trans
      (Equiv.sumCompl (· ∈ Set.range g))
  let E : (Fin m → Fin 5) ≃ (Fin 5 → Fin 5) × (C → Fin 5) :=
    (e.symm.arrowCongr (Equiv.refl (Fin 5))).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have eval (f : Fin m → Fin 5) (i : Fin 5) : (E f).1 i = f (g i) := rfl
  have same : bad g = (badFive ×ˢ (univ : Finset (C → Fin 5))).map E.symm.toEmbedding := by
    ext f
    simp only [bad, badFive, mem_filter, mem_univ, true_and, mem_map_equiv,
      Equiv.symm_symm, mem_product, and_true]
    rw [show (E f).1 = (fun i => f (g i)) from funext (eval f)]
  have allcols : 5^m = 3125 * Fintype.card (C → Fin 5) := by
    calc
      _ = Fintype.card (Fin m → Fin 5) := by simp
      _ = _ := Fintype.card_congr E
      _ = _ := by rw [Fintype.card_prod]; norm_num
  rw [same,card_map,card_product,card_univ,badFive_card,allcols]
  omega

/-- Exact first-moment existence with an integer certificate and no
independence assumptions about the five-row collision events. -/
theorem perfect_exists (m n : ℕ) (small : m^5 * 601^n < 625^n) :
    ∃ H : Fin m → Fin n → Fin 5, FivePerfect H := by
  classical
  let cols := Fin m → Fin 5
  let F := (univ : Finset (Fin 5 ↪ Fin m)).biUnion
    (fun g => Fintype.piFinset (fun _ : Fin n => bad g))
  have injections : Fintype.card (Fin 5 ↪ Fin m) ≤ m^5 := by
    simpa using Fintype.card_le_of_injective
      (fun g : Fin 5 ↪ Fin m => (g : Fin 5 → Fin m)) DFunLike.coe_injective
  have scale (g : Fin 5 ↪ Fin m) :
      (Fintype.piFinset (fun _ : Fin n => bad g)).card * 625^n = (601 * 5^m)^n := by
    rw [Fintype.card_piFinset_const, ← mul_pow, column_count]
  have total : F.card * 625^n ≤ m^5 * (601*5^m)^n := by
    calc
      _ ≤ (∑ g : Fin 5 ↪ Fin m, (Fintype.piFinset (fun _ : Fin n => bad g)).card) * 625^n :=
        Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ _g : Fin 5 ↪ Fin m, (601*5^m)^n := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun g _ => scale g)
      _ = Fintype.card (Fin 5 ↪ Fin m) * (601*5^m)^n := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ injections
  have few : F.card < (univ : Finset (Fin n → cols)).card := by
    have h : F.card * 625^n < (5^m)^n * 625^n := calc
      _ ≤ _ := total
      _ = (m^5*601^n)*(5^m)^n := by rw [mul_pow]; ring
      _ < 625^n*(5^m)^n := Nat.mul_lt_mul_of_pos_right small (by positivity)
      _ = _ := Nat.mul_comm _ _
    have ht : F.card < (5^m)^n := by
      by_contra! hg
      exact h.not_ge (Nat.mul_le_mul_right _ hg)
    simpa [cols] using ht
  obtain ⟨f,_,hf⟩ := exists_mem_notMem_of_card_lt_card few
  refine ⟨fun a j => f j a, ?_⟩
  intro g hg
  let e : Fin 5 ↪ Fin m := ⟨g,fun a b => hg a b⟩
  by_contra! missing
  apply hf
  refine mem_biUnion.mpr ⟨e,mem_univ _, Fintype.mem_piFinset.mpr ?_⟩
  intro j
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  intro onto
  obtain ⟨z,hz⟩ := missing j
  obtain ⟨i,hi⟩ := onto z
  exact hz i hi

end Erdos77PaleyPerfectHash

#print axioms Erdos77PaleyPerfectHash.column_count
#print axioms Erdos77PaleyPerfectHash.perfect_exists
