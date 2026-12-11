import SmallNeighborhoods

namespace OrdinalRay

open Cardinal Ordinal Set SimpleGraph
open scoped Cardinal

/-- A family of at most κ reservoirs of size at least κ admits an
independent system of distinct representatives. -/
theorem independent_transversal_cardinal {T V : Type} [Nonempty T] {κ : Cardinal.{0}}
    (infinite : ℵ₀ ≤ κ) (bound : #T ≤ κ) (G : SimpleGraph V)
    (closed : SmallNeighborhoodUnions κ G) (B : T → Set V) (large : ∀ i, κ ≤ #(B i)) :
    ∃ f : T → V, (∀ t, f t ∈ B t) ∧ Function.Injective f ∧
      ∀ s t, s ≠ t → ¬ G.Adj (f s) (f t) := by
  classical
  let K := κ.ord.ToType
  have mkK : #K = κ := by simp [K]
  have initial (i : K) : #(Set.Iio i) < κ := (Cardinal.mk_Iio_lt i (by simp [K])).trans_eq mkK
  obtain ⟨e⟩ := (Cardinal.le_def T K).mp (bound.trans_eq mkK.symm)
  let slot : K → T := Function.invFun e
  have back : ∀ t, slot (e t) = t := Function.leftInverse_invFun e.injective
  obtain ⟨g, mem, inj, free⟩ := independent_schedule_small_neighborhoods infinite initial G closed
    (fun i => B (slot i)) (fun i => large (slot i))
  refine ⟨fun t => g (e t), fun t => by simpa only [back] using mem (e t), inj.comp e.injective, ?_⟩
  intro s t ne
  rcases lt_or_gt_of_ne (e.injective.ne ne) with lt | gt
  · exact free _ _ lt
  · exact fun edge => free _ _ gt edge.symm

/-- Repeating each reservoir κ times gives one independent set meeting
every one of them in at least κ vertices. -/
theorem simultaneous_cardinal_reservoirs {J V : Type} [Nonempty J] {κ : Cardinal.{0}}
    (infinite : ℵ₀ ≤ κ) (width : #J ≤ κ)
    (G : SimpleGraph V) (closed : SmallNeighborhoodUnions κ G)
    (B : J → Set V) (large : ∀ i, κ ≤ #(B i)) :
    ∃ S : Set V, G.IsIndepSet S ∧ ∀ i, κ ≤ #(S ∩ B i : Set V) := by
  classical
  let K := κ.ord.ToType
  have mkK : #K = κ := by simp [K]
  have kpos : 0 < #K := mkK ▸ (Cardinal.aleph0_pos.trans_le infinite)
  let _ : Nonempty K := Cardinal.mk_ne_zero_iff.mp kpos.ne'
  have size : #(J × K) ≤ κ := by
    simp only [Cardinal.mk_prod, Cardinal.lift_id, mkK]
    calc
      #J * κ ≤ κ * κ := by gcongr
      _ = κ := Cardinal.mul_eq_self infinite
  obtain ⟨f, mem, inj, free⟩ := independent_transversal_cardinal infinite size G closed
    (fun x : J × K => B x.1) (fun x => large x.1)
  refine ⟨Set.range f, (isIndepSet_iff G).mpr ?_, ?_⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
    exact free i j (fun eq => ne (congrArg f eq))
  · intro i
    let g (k : K) : (Set.range f ∩ B i : Set V) := ⟨f (i,k), ⟨⟨_,rfl⟩, mem (i,k)⟩⟩
    have gi : Function.Injective g := fun _ _ eq => congrArg Prod.snd (inj (congrArg Subtype.val eq))
    exact mkK ▸ Cardinal.mk_le_of_injective gi

end OrdinalRay

#print axioms OrdinalRay.independent_transversal_cardinal
#print axioms OrdinalRay.simultaneous_cardinal_reservoirs
