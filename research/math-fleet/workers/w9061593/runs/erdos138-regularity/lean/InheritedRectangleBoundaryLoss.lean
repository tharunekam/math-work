import OriginalProjectionExceptionCost

namespace OMA.OriginalChartCover
open Finset Classical
open scoped BigOperators

/-- Unnormalized mass estimate for removing a thin set in any original
axis of a variable-side rectangle. No product assumption is imposed on
the marked subset. -/
theorem original_rectangular_axis_loss {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] (S : Finset ((i : I) → X i))
    (E : ∀ i, Finset (X i)) (K T : ℕ) (wide : ∀ i, K ≤ Fintype.card (X i))
    (thin : ∀ i, (E i).card ≤ T) :
    (S.filter (fun x => ∃ i, x i ∈ E i)).card*K ≤
      Fintype.card I*T*Fintype.card ((i : I) → X i) := by
  classical
  let volume := Fintype.card ((i : I) → X i)
  let rest (i : I) := Fintype.card ((j : {j : I // j ≠ i}) → X j.val)
  let bad (i : I) := S.filter (fun x => x i ∈ E i)
  have cover : S.filter (fun x => ∃ i, x i ∈ E i) ⊆ univ.biUnion bad := by
    intro x hx
    obtain ⟨hs,i,hi⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hs,hi⟩⟩
  have cap (i : I) (z : X i) : (S.filter (fun x => x i=z)).card ≤ rest i := by
    let B := S.filter (fun x => x i=z)
    let dropCoord (x : B) (j : {j : I // j ≠ i}) : X j.val := x.val j.val
    have inj : Function.Injective dropCoord := by
      intro u v eq
      apply Subtype.ext
      funext j
      by_cases same : j=i
      · subst j
        exact (mem_filter.mp u.property).2.trans (mem_filter.mp v.property).2.symm
      · exact congrFun eq ⟨j,same⟩
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective dropCoord inj
  have factor (i : I) : volume=Fintype.card (X i)*rest i := by
    simpa only [volume,rest,Fintype.card_prod] using Fintype.card_congr (Equiv.piSplitAt i X)
  have one (i : I) : (bad i).card*K ≤ T*volume := by
    have loss := cost_of_projected_exceptions S (E i) (fun x => x i) (rest i) (fun z _ => cap i z)
    calc
      _ ≤ ((E i).card*rest i)*Fintype.card (X i) := Nat.mul_le_mul loss (wide i)
      _ = (E i).card*volume := by rw [factor]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (thin i)
  calc
    _ ≤ (∑ i, (bad i).card)*K := Nat.mul_le_mul_right _ ((card_le_card cover).trans card_biUnion_le)
    _ = ∑ i, (bad i).card*K := Finset.sum_mul _ _ _
    _ ≤ ∑ _i : I, T*volume := Finset.sum_le_sum (fun i _ => one i)
    _ = _ := by simp [volume,mul_assoc]

/-- Charge both edge strips of an ordinary interval, including all
rounding and even when the two strips overlap. -/
theorem ordinary_boundary_strip_card (L R : ℕ) :
    (univ.filter (fun j : Fin L => j.val<R ∨ L ≤ j.val+R)).card ≤ 2*R := by
  classical
  let low := univ.filter (fun j : Fin L => j.val<R)
  let high := univ.filter (fun j : Fin L => L ≤ j.val+R)
  have small : low.card ≤ R := by
    let f (x : low) : Fin R := ⟨x.val.val,(mem_filter.mp x.property).2⟩
    have inj : Function.Injective f := fun _ _ eq => Subtype.ext (Fin.ext (congrArg (fun z : Fin R => z.val) eq))
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f inj
  have back (x : high) : L-1-x.val.val < R := by
    have h := (mem_filter.mp x.property).2
    have inside := x.val.isLt
    omega
  have small' : high.card ≤ R := by
    let f (x : high) : Fin R := ⟨L-1-x.val.val,back x⟩
    have inj : Function.Injective f := by
      intro x y eq
      apply Subtype.ext
      apply Fin.ext
      have same : L-1-x.val.val=L-1-y.val.val := congrArg Fin.val eq
      have hx := x.val.isLt
      have hy := y.val.isLt
      omega
    simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f inj
  have sub : univ.filter (fun j : Fin L => j.val<R ∨ L ≤ j.val+R) ⊆ low ∪ high := by
    intro j hj
    rcases (mem_filter.mp hj).2 with left | right
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,left⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,right⟩)
  exact ((card_le_card sub).trans (Finset.card_union_le low high)).trans (by omega)

/-- In the original parent cell, removing every face boundary of radius R
costs at most 2·n·R/K of its full volume. The estimate counts actual
original marked sites and handles nonuniform widths simultaneously. -/
theorem faithful_parent_boundary_cost {I : Type*} [Fintype I] [DecidableEq I]
    (len : I → ℕ) (S : Finset ((i : I) → Fin (len i))) (R K : ℕ) (wide : ∀ i, K ≤ len i) :
    (S.filter (fun x => ∃ i, (x i).val<R ∨ len i ≤ (x i).val+R)).card*K ≤
      Fintype.card I*(2*R)*Fintype.card ((i : I) → Fin (len i)) := by
  classical
  let E (i : I) := univ.filter (fun j : Fin (len i) => j.val<R ∨ len i ≤ j.val+R)
  simpa only [E,mem_filter,mem_univ,true_and] using original_rectangular_axis_loss S E K (2*R)
    (fun i => by simpa only [Fintype.card_fin] using wide i)
    (fun i => ordinary_boundary_strip_card (len i) R)

end OMA.OriginalChartCover
