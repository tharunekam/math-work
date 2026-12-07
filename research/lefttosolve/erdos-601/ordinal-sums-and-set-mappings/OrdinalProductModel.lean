import OrdinalModels
import Mathlib.Data.Nat.Nth

/-! The first infinite ordinal has a tree presentation, and multiplication by omega preserves one. -/

namespace OrdinalRay.OrdinalModel

open Ordinal

noncomputable def omegaModel : OrdinalModel ω := by
  classical
  let r := fun i j : ℕ => i < j
  let e := (Ordinal.type_eq.mp
    ((Ordinal.type_nat_lt : Ordinal.type r = ω).trans (Ordinal.type_toType ω).symm)).some
  refine { tree := .leaf, label := e, proper := e.injective, full := ?_ }
  intro S pos
  let f := Nat.nth (fun n : ℕ => e n ∈ S)
  have mono : StrictMono f := Nat.nth_strictMono pos
  let intoS : r ↪r (fun x y : S => x < y) :=
    { toEmbedding :=
        { toFun := fun n => ⟨e (f n), Nat.nth_mem_of_infinite pos n⟩
          inj' := fun _ _ h => mono.injective (e.injective (congrArg Subtype.val h)) }
      map_rel_iff' := by
        intro i j
        change e (f i) < e (f j) ↔ i < j
        exact e.map_rel_iff.trans mono.lt_iff_lt }
  simpa only [r, Ordinal.type_nat_lt] using intoS.ordinal_type_le

private abbrev blockOrder (α : Ordinal.{0}) :=
  Prod.Lex (fun i j : ℕ => i < j) (fun x y : α.ToType => x < y)

/-- Each of infinitely many selected columns contains a full copy of α. The
sum of those copies in increasing column order has type α times omega. -/
noncomputable def timesOmega {α : Ordinal.{0}} (P : OrdinalModel α) : OrdinalModel (α*ω) := by
  classical
  have value : Ordinal.type (blockOrder α) = α*ω := by
    change Ordinal.type (Prod.Lex (fun i j : ℕ => i < j) (fun x y : α.ToType => x < y)) = _
    rw [Ordinal.type_prod_lex, Ordinal.type_nat_lt, Ordinal.type_toType]
  let e := (Ordinal.type_eq.mp (value.trans (Ordinal.type_toType (α*ω)).symm)).some
  let colEmb (n : ℕ) : α.ToType ↪ (α*ω).ToType :=
    { toFun := fun x => e (n,x)
      inj' := fun _ _ h => congrArg Prod.snd (e.injective h) }
  refine { tree := .node (fun _ => P.tree), label := fun x => colEmb x.1 (P.label x.2),
           proper := ?_, full := ?_ }
  · intro n
    exact P.tree.leafInj_comp P.label (colEmb n) P.proper
  · intro S pos
    let B (n : ℕ) : Set α.ToType := colEmb n ⁻¹' S
    let active := {n : ℕ | P.tree.Positive (P.label ⁻¹' B n)}
    have many : active.Infinite := pos
    let col := Nat.nth (fun n => n ∈ active)
    have cm : StrictMono col := Nat.nth_strictMono many
    have rows (n : ℕ) : Nonempty
        ((fun x y : α.ToType => x < y) ↪r (fun x y : B (col n) => x < y)) := by
      apply Ordinal.type_le_iff'.mp
      rw [Ordinal.type_toType]
      exact P.full _ (Nat.nth_mem_of_infinite many n)
    let row (n : ℕ) := (rows n).some
    let f (p : ℕ × α.ToType) := (col p.1, (row p.1 p.2).val)
    have inj : Function.Injective f := by
      rintro ⟨i,x⟩ ⟨j,y⟩ eq
      have ij : i = j := cm.injective (congrArg Prod.fst eq)
      subst j
      exact Prod.ext rfl ((row i).injective (Subtype.ext (congrArg Prod.snd eq)))
    let intoS : blockOrder α ↪r (fun x y : S => x < y) :=
      { toEmbedding :=
          { toFun := fun p => ⟨e (f p), (row p.1 p.2).property⟩
            inj' := fun _ _ h => inj (e.injective (congrArg Subtype.val h)) }
        map_rel_iff' := by
          rintro ⟨i,x⟩ ⟨j,y⟩
          change e (f (i,x)) < e (f (j,y)) ↔ blockOrder α (i,x) (j,y)
          rw [e.map_rel_iff]
          simp only [blockOrder, Prod.lex_def]
          change (col i < col j ∨ col i = col j ∧ (row i x).val < (row j y).val) ↔
            (i < j ∨ i = j ∧ x < y)
          constructor
          · rintro (lt | ⟨ij,xy⟩)
            · exact Or.inl (cm.lt_iff_lt.mp lt)
            · obtain rfl := cm.injective ij
              exact Or.inr ⟨rfl, (row i).map_rel_iff.mp xy⟩
          · rintro (lt | ⟨rfl,xy⟩)
            · exact Or.inl (cm lt)
            · exact Or.inr ⟨rfl, (row i).map_rel_iff.mpr xy⟩ }
    simpa only [value] using intoS.ordinal_type_le

end OrdinalRay.OrdinalModel

#print axioms OrdinalRay.OrdinalModel.omegaModel
#print axioms OrdinalRay.OrdinalModel.timesOmega
