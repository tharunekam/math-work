import GroupedReservoirTargets

namespace OrdinalRay

open Set SimpleGraph Filter Cardinal
open scoped Cardinal

/-- For fewer than κ reservoirs, Martin's axiom at κ requirements yields an
independent set meeting every reservoir in κ points, including at regular
uncountable κ. Each row uses a single uniform ultrafilter for all its tails. -/
theorem independently_hit_large_reservoirs_in_full_size {V I : Type} {κ : Cardinal}
    (reg : κ.IsRegular) (width : #I < κ) (ma : MartinAxiomFor (I × κ.ord.ToType))
    (G : SimpleGraph V) (rayless : ¬ HasRay G) (A : I → Set V) (large : ∀ i, κ ≤ #(A i)) :
    ∃ S : Set V, G.IsIndepSet S ∧ ∀ i, κ ≤ #(S ∩ A i : Set V) := by
  classical
  let K := κ.ord.ToType
  have mkK : #K = κ := by simp [K]
  let e (i : I) : K ↪ A i := Classical.choice ((Cardinal.le_def _ _).mp (mkK.le.trans (large i)))
  let f (i : I) (k : K) : V := (e i k).val
  have inj (i : I) : Function.Injective (f i) := fun _ _ h => (e i).injective (Subtype.ext h)
  have big (i : I) : κ ≤ #(Set.range (f i)) := by
    have h := Cardinal.mk_range_eq_of_injective (inj i)
    simpa only [Cardinal.lift_id, mkK] using h.ge
  choose U uniform onRange using fun i => uniform_ultrafilter_on_reservoir reg (Set.range (f i)) (big i)
  let T (p : I × K) := Set.range (f p.1) ∩ (f p.1 '' Set.Iio p.2)ᶜ
  have tails (p : I × K) : T p ∈ U p.1 := by
    have initial : #(Set.Iio p.2) < κ := (Cardinal.mk_Iio_lt p.2 (by simp [K])).trans_eq mkK
    have small : #(f p.1 '' Set.Iio p.2) < κ := Cardinal.mk_image_le.trans_lt initial
    exact inter_mem (onRange p.1) (uniform p.1 (compl_mem_cocardinal_of_card_lt small))
  obtain ⟨S,ind,hit⟩ := independent_hitting_grouped_uniform_targets ma reg width G rayless U uniform
    Prod.fst T tails
  refine ⟨S,ind,fun i => ?_⟩
  let C : Set K := {k | f i k ∈ S}
  have cof : IsCofinal C := by
    intro k
    obtain ⟨x,hS,⟨l,rfl⟩,outside⟩ := hit (i,k)
    exact ⟨l,hS,le_of_not_gt (fun h => outside ⟨l,h,rfl⟩)⟩
  have lower : κ ≤ #C := by
    simpa only [K,Ordinal.cof_toType,reg.cof_ord] using Order.cof_le cof
  let g (k : C) : (S ∩ A i : Set V) := ⟨f i k.val,k.property,(e i k.val).property⟩
  have gi : Function.Injective g := fun _ _ h =>
    Subtype.ext (inj i (congrArg (fun z : (S ∩ A i : Set V) => z.val) h))
  exact lower.trans (Cardinal.mk_le_of_injective gi)

end OrdinalRay

#print axioms OrdinalRay.independently_hit_large_reservoirs_in_full_size
