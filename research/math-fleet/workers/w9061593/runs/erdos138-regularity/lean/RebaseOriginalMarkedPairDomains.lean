import CoverActualMarkedRowsByHeightPairs
import StraightenOriginalRebasedHeightPairs

open Finset Classical OMA.AP4Counting
open scoped BigOperators

namespace E138Regularity.PhysicalProbeSampling

/-- The natural embedding of a bounded ordinary parent into a fresh
prime keeps every genuine paired horizontal position. In particular
the per-pair site count furnishes a density bound in the ambient
prime, including when the ordinary parent is shorter than the prime. -/
theorem rebase_original_marked_pair_domains {P W : ℕ} [Fact P.Prime]
    {H : Type*} [Fintype H] [Nonempty H] (S : Finset (Fin W × H))
    (h T u : ℕ) (up : 0<u) (fits : W≤P)
    (budget : Fintype.card H*Fintype.card H*u≤h*(h-1)*T)
    {η : ℝ} (loss : η*(P:ℝ)*(Fintype.card H:ℝ)≤(u:ℝ)) :
    ∃ (pairs : List (H × H)) (R : Finset (Fin W × H))
      (D : Fin pairs.length → Finset (ZMod P)), R ⊆ S ∧
      R.card<W*(h-1)+T ∧ pairs.length*u≤S.card ∧
      (∀ i, (pairs.get i).1≠(pairs.get i).2 ∧ η≤density (D i) ∧
        ∀ x ∈ D i, ∃ j : Fin W, x.val=j.val ∧ (j,(pairs.get i).1) ∈ S ∧ (j,(pairs.get i).2) ∈ S) ∧
      ∀ w ∈ S, w ∈ R ∨ ∃ i, ((w.1.val:ℕ):ZMod P) ∈ D i := by
  classical
  obtain ⟨pairs,R,sub,small,count,floors,all⟩ :=
    cover_actual_marked_rows_by_sized_height_pairs S h T u up budget
  let emb (j : Fin W) : ZMod P := (j.val:ZMod P)
  have rep (j : Fin W) : (emb j).val=j.val := ZMod.val_natCast_of_lt (j.isLt.trans_le fits)
  have inj : Function.Injective emb := by
    intro j k eq
    exact Fin.ext ((rep j).symm.trans ((congrArg ZMod.val eq).trans (rep k)))
  let xs (a : H × H) := univ.filter (fun j : Fin W => (j,a.1) ∈ S ∧ (j,a.2) ∈ S)
  let D (i : Fin pairs.length) := (xs (pairs.get i)).image emb
  have hp : 0<(P:ℝ) := by exact_mod_cast (Fact.out : P.Prime).pos
  have hh : 0<(Fintype.card H:ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨pairs,R,D,sub,?_,count,?_,?_⟩
  · simpa only [Fintype.card_fin] using small
  · intro i
    obtain ⟨ne,enough⟩ := floors (pairs.get i) (List.get_mem pairs i)
    have card : (D i).card=(xs (pairs.get i)).card := Finset.card_image_of_injective _ inj
    refine ⟨ne,?_,?_⟩
    · rw [density_eq_card,ZMod.card,le_div_iff₀ hp,card]
      change u≤(xs (pairs.get i)).card*Fintype.card H at enough
      have bottom : η*(P:ℝ)*(Fintype.card H:ℝ)≤((xs (pairs.get i)).card:ℝ)*(Fintype.card H:ℝ) :=
        loss.trans (by exact_mod_cast enough)
      by_contra! deficient
      exact (not_lt_of_ge bottom) (mul_lt_mul_of_pos_right deficient hh)
    · intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact ⟨j,rep j,(mem_filter.mp hj).2⟩
  · intro w hw
    rcases all w hw with miss|⟨a,ha,ls,rs,_⟩
    · exact Or.inl miss
    · obtain ⟨i,hi⟩ := List.mem_iff_get.mp ha
      refine Or.inr ⟨i,mem_image.mpr ⟨w.1,?_,rfl⟩⟩
      exact mem_filter.mpr ⟨mem_univ _,by simpa only [hi] using And.intro ls rs⟩

end E138Regularity.PhysicalProbeSampling
