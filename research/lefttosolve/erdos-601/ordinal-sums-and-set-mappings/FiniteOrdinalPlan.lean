import OrdinalModels

/-! Finite ordered sums of represented ordinals can be realized in one independent set. -/

namespace OrdinalRay

open Ordinal SimpleGraph

private def pushTask {V W : Type} (e : V ↪ W) (p : RankTree.Mapped V) : RankTree.Mapped W :=
  ⟨p.shape, e ∘ p.label, p.shape.leafInj_comp p.label e p.proper, p.address⟩

/-- A decomposable ordinal needs several simultaneous positive requests, one
for each summand. An individual request always has a prime notion of positivity. -/
structure OrdinalPlan (α : Ordinal.{0}) where
  tasks : Finset (RankTree.Mapped α.ToType)
  full : ∀ S : Set α.ToType,
    (∀ p ∈ tasks, p.shape.Positive (p.label ⁻¹' S)) → α ≤ typeLT S

namespace OrdinalPlan

theorem partition {α : Ordinal.{0}} (P : OrdinalPlan α) : Erdos601.HasPathOrIndepSetOfType α := by
  classical
  intro G
  by_cases hr : HasRay G
  · exact Or.inl hr
  let D := RankTree.Mapped.system α.ToType
  have positive : ∀ i ∈ P.tasks, D.positive i Set.univ := fun i _ => i.shape.positive_univ
  obtain ⟨S, indep, done⟩ := D.independent_positive_family G hr P.tasks positive
  exact Or.inr ⟨S, indep, le_antisymm ((Ordinal.type_set_le _).trans (Ordinal.type_toType _).le)
    (P.full S done)⟩

noncomputable def singleton {α : Ordinal.{0}} (P : OrdinalModel α) : OrdinalPlan α := by
  classical
  let p : RankTree.Mapped α.ToType := ⟨P.tree, P.label, P.proper, []⟩
  exact ⟨{p}, fun S all => P.full S (all p (Finset.mem_singleton_self p))⟩

def zero : OrdinalPlan 0 := ⟨∅, fun _ _ => bot_le⟩

private abbrev ltOf (α : Ordinal.{0}) := fun x y : α.ToType => x < y

noncomputable def add {α β : Ordinal.{0}} (P : OrdinalPlan α) (Q : OrdinalPlan β) :
    OrdinalPlan (α+β) := by
  classical
  have value : Ordinal.type (Sum.Lex (ltOf α) (ltOf β)) = α+β := by
    change Ordinal.type (Sum.Lex (fun x y : α.ToType => x < y) (fun x y : β.ToType => x < y)) = _
    rw [Ordinal.type_sum_lex, Ordinal.type_toType, Ordinal.type_toType]
  let e := (Ordinal.type_eq.mp (value.trans (Ordinal.type_toType (α+β)).symm)).some
  let left := (RelEmbedding.sumLexInl (ltOf α) (ltOf β)).trans e.toRelEmbedding
  let right := (RelEmbedding.sumLexInr (ltOf α) (ltOf β)).trans e.toRelEmbedding
  let L := pushTask left.toEmbedding
  let R := pushTask right.toEmbedding
  refine ⟨P.tasks.image L ∪ Q.tasks.image R, ?_⟩
  intro S met
  let A := left ⁻¹' S
  let B := right ⁻¹' S
  have la : α ≤ typeLT A := P.full A (by
    intro p hp
    exact met (L p) (Finset.mem_union_left _ (Finset.mem_image_of_mem L hp)))
  have rb : β ≤ typeLT B := Q.full B (by
    intro p hp
    exact met (R p) (Finset.mem_union_right _ (Finset.mem_image_of_mem R hp)))
  let ea : (fun x y : A => x < y) ↪r ltOf α := ⟨Function.Embedding.subtype _, Iff.rfl⟩
  let eb : (fun x y : B => x < y) ↪r ltOf β := ⟨Function.Embedding.subtype _, Iff.rfl⟩
  let both := (ea.sumLexMap eb).trans e.toRelEmbedding
  have inside : ∀ x, both x ∈ S := by
    rintro (x | y)
    · exact x.property
    · exact y.property
  let intoS : Sum.Lex (fun x y : A => x < y) (fun x y : B => x < y) ↪r
      (fun a b : S => a < b) :=
    { toEmbedding :=
        { toFun := fun x => ⟨both x, inside x⟩
          inj' := fun _ _ h => both.injective (congrArg Subtype.val h) }
      map_rel_iff' := both.map_rel_iff }
  have h := intoS.ordinal_type_le
  rw [Ordinal.type_sum_lex] at h
  exact (add_le_add la rb).trans h

theorem nat_multiple {α : Ordinal.{0}} (P : OrdinalPlan α) (n : ℕ) :
    Nonempty (OrdinalPlan (α*n)) := by
  induction n with
  | zero => simpa using (show Nonempty (OrdinalPlan 0) from ⟨zero⟩)
  | succ n ih =>
    obtain ⟨Q⟩ := ih
    simpa only [Nat.cast_succ, mul_add, mul_one] using
      (show Nonempty (OrdinalPlan (α * (n : Ordinal) + α)) from ⟨Q.add P⟩)

end OrdinalPlan
end OrdinalRay

#print axioms OrdinalRay.OrdinalPlan.partition
#print axioms OrdinalRay.OrdinalPlan.add
#print axioms OrdinalRay.OrdinalPlan.nat_multiple
