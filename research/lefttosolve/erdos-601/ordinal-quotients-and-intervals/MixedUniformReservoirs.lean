import UniformReservoirHitting

namespace OrdinalRay

open Set SimpleGraph Filter Cardinal
open scoped Cardinal

/-- Different rows may use different regular cardinals. The same finite blocker
family has small union separately at each row's own regular cardinal. -/
theorem independent_hitting_mixed_uniform_targets {V I J : Type} (ma : MartinAxiomFor J)
    (κ : I → Cardinal) (reg : ∀ i, (κ i).IsRegular) (width : ∀ i, #I < κ i)
    (G : SimpleGraph V) (rayless : ¬ HasRay G) (U : I → Ultrafilter V)
    (uniform : ∀ i, (U i : Filter V) ≤ cocardinal V (reg i)) (row : J → I)
    (T : J → Set V) (large : ∀ j, T j ∈ U (row j)) :
    ∃ S : Set V, G.IsIndepSet S ∧ ∀ j, (S ∩ T j).Nonempty := by
  classical
  let B (i : I) := {x : V | G.neighborSet x ∈ U i}
  have free (i : I) : (U i : Filter V) ≤ cofinite := by
    apply (uniform i).trans
    intro T hT
    simpa using (mem_cofinite.mp hT).compl_mem_cocardinal (hreg := reg i)
  have finite (i : I) : (B i).Finite :=
    finite_large_neighborhoods G rayless (fun S => S ∈ U i)
      (fun _ _ h k => infinite_of_mem_free_ultrafilter (U i) (free i) (inter_mem h k))
  have clean (i : I) : (⋃ j, B j)ᶜ ∈ U i := by
    apply uniform i
    rw [Set.compl_iUnion]
    exact (cardinal_iInter_mem (width i)).mpr (fun j => (finite j).compl_mem_cocardinal)
  have safe (j : J) (x : V) (hx : x ∈ (⋃ i, B i)ᶜ) :
      G.neighborSet x ∉ U (row j) := fun bad => hx (Set.mem_iUnion.mpr ⟨row j,bad⟩)
  obtain ⟨S,_,ind,hit⟩ := independent_hitting_set_of_ultrafilters ma G rayless _ T
    (fun j => U (row j)) (fun j => clean (row j)) large safe
  exact ⟨S,ind,hit⟩

/-- One independent set attains every prescribed regular row cardinal, even
when these cardinals are unbounded in a singular limit. The axiom is indexed
by the disjoint union of the tail requests. -/
theorem independently_hit_mixed_regular_reservoirs {V I : Type} (κ : I → Cardinal)
    (reg : ∀ i, (κ i).IsRegular) (width : ∀ i, #I < κ i)
    (ma : MartinAxiomFor (Σ i, (κ i).ord.ToType)) (G : SimpleGraph V) (rayless : ¬ HasRay G)
    (A : I → Set V) (large : ∀ i, κ i ≤ #(A i)) :
    ∃ S : Set V, G.IsIndepSet S ∧ ∀ i, κ i ≤ #(S ∩ A i : Set V) := by
  classical
  let K (i : I) := (κ i).ord.ToType
  have mkK (i : I) : #(K i) = κ i := by simp [K]
  let e (i : I) : K i ↪ A i := Classical.choice ((Cardinal.le_def _ _).mp ((mkK i).le.trans (large i)))
  let f (i : I) (k : K i) : V := (e i k).val
  have inj (i : I) : Function.Injective (f i) := fun _ _ h => (e i).injective (Subtype.ext h)
  have big (i : I) : κ i ≤ #(Set.range (f i)) := by
    simpa only [Cardinal.lift_id,mkK i] using (Cardinal.mk_range_eq_of_injective (inj i)).ge
  choose U uniform onRange using fun i => uniform_ultrafilter_on_reservoir (reg i) (Set.range (f i)) (big i)
  let T (p : Σ i, K i) := Set.range (f p.1) ∩ (f p.1 '' Set.Iio p.2)ᶜ
  have tails (p : Σ i, K i) : T p ∈ U p.1 := by
    have initial : #(Set.Iio p.2) < κ p.1 :=
      (Cardinal.mk_Iio_lt p.2 (by simp [K])).trans_eq (mkK p.1)
    have small : #(f p.1 '' Set.Iio p.2) < κ p.1 := Cardinal.mk_image_le.trans_lt initial
    exact inter_mem (onRange p.1) (uniform p.1 (compl_mem_cocardinal_of_card_lt small))
  obtain ⟨S,ind,hit⟩ := independent_hitting_mixed_uniform_targets ma κ reg width G rayless U uniform
    Sigma.fst T tails
  refine ⟨S,ind,fun i => ?_⟩
  let C : Set (K i) := {k | f i k ∈ S}
  have cof : IsCofinal C := by
    intro k
    obtain ⟨x,hS,⟨l,rfl⟩,outside⟩ := hit ⟨i,k⟩
    exact ⟨l,hS,le_of_not_gt (fun h => outside ⟨l,h,rfl⟩)⟩
  have lower : κ i ≤ #C := by
    simpa only [K,Ordinal.cof_toType,(reg i).cof_ord] using Order.cof_le cof
  let g (k : C) : (S ∩ A i : Set V) := ⟨f i k.val,k.property,(e i k.val).property⟩
  have gi : Function.Injective g := fun _ _ h =>
    Subtype.ext (inj i (congrArg (fun z : (S ∩ A i : Set V) => z.val) h))
  exact lower.trans (Cardinal.mk_le_of_injective gi)

end OrdinalRay

#print axioms OrdinalRay.independent_hitting_mixed_uniform_targets
#print axioms OrdinalRay.independently_hit_mixed_regular_reservoirs
