import W868Draft.CofinalBlocks

set_option autoImplicit false
set_option warningAsError true

namespace W868.CofinalBlocks
universe u v

/-- A family smaller than the cofinality has bounded image. -/
theorem bounded_small {X K : Type u} [LinearOrder X] [NoMaxOrder X]
    (small : Cardinal.mk K < Order.cof X) (f : K → X) :
    ∃ b, ∀ k, f k ≤ b := by
  have bounded : BddAbove (Set.range f) :=
    not_isCofinal_iff_bddAbove.mp (fun h => small.not_ge ((Order.cof_le h).trans Cardinal.mk_range_le))
  obtain ⟨b, hb⟩ := bounded
  exact ⟨b, fun k => hb (Set.mem_range_self k)⟩

/-- The order type hypothesis is weak enough to include a full initial cardinal. -/
theorem small_predecessors {I : Type u} [LinearOrder I] [WellFoundedLT I]
    {κ : Cardinal.{u}} (fit : Ordinal.type ((· < ·) : I → I → Prop) ≤ κ.ord) (i : I) :
    Cardinal.mk {j : I // j < i} < κ := by
  rw [← Ordinal.card_typein (r := ((· < ·) : I → I → Prop))]
  exact Cardinal.lt_ord.mp ((Ordinal.typein_lt_type _ i).trans_le fit)

/-- One colour on finite blocks of a regular initial cardinal contains every
disjoint shuffled layout up to the full initial ordinal. -/
theorem regular_layout {K : Type u} (κ : Cardinal.{u}) (reg : κ.IsRegular)
    (small : Cardinal.mk K < κ) (n : ℕ) (paint : List κ.ord.ToType → K) :
    ∃ k, ∀ (Rows : Type v) (I : Type u) [LinearOrder I] [WellFoundedLT I],
      Ordinal.type ((· < ·) : I → I → Prop) ≤ κ.ord →
      ∀ ix : (Σ _ : Rows, Fin n) ≃ I,
      (∀ b, StrictMono (fun j : Fin n => ix ⟨b,j⟩)) →
      ∃ f : I → κ.ord.ToType, StrictMono f ∧
        ∀ b : Rows, paint (history (fun j => f (ix ⟨b,j⟩)) n (le_refl _)) = k := by
  have hcof : Order.cof κ.ord.ToType = κ := by
    rw [Ordinal.cof_toType]
    exact le_antisymm (Ordinal.cof_ord_le _) reg.le_cof_ord
  have infiniteCof : Cardinal.aleph0 ≤ Order.cof κ.ord.ToType := reg.aleph0_le.trans_eq hcof.symm
  let : NoMaxOrder κ.ord.ToType :=
    (noTopOrder_iff_noMaxOrder _).1 (Order.cof_ne_one_iff.mp
      ((Order.aleph0_le_cof_iff.mp infiniteCof).ne'))
  let : Nonempty κ.ord.ToType := Order.cof_ne_zero_iff.mp
    (ne_of_gt (lt_trans zero_lt_one (Order.aleph0_le_cof_iff.mp infiniteCof)))
  obtain ⟨k, use⟩ := homogeneous_layout (bounded_small (small.trans_eq hcof.symm)) paint n
  refine ⟨k, ?_⟩
  intro Rows I _ _ fit ix inRow
  apply use Rows I wellFounded_lt ?_ ix inRow
  intro i g
  obtain ⟨b,hb⟩ := bounded_small ((small_predecessors fit i).trans_eq hcof.symm)
    (fun j : {j : I // j < i} => g j.val j.property)
  exact ⟨b, fun j h => hb ⟨j,h⟩⟩

/-- Concrete successor-cardinal form, with no regularity or recursion premises. -/
theorem successor_layout {K : Type u} (infiniteK : Cardinal.aleph0 ≤ Cardinal.mk K)
    (n : ℕ) (paint : List (Order.succ (Cardinal.mk K)).ord.ToType → K) :
    ∃ k, ∀ (Rows : Type v) (I : Type u) [LinearOrder I] [WellFoundedLT I],
      Ordinal.type ((· < ·) : I → I → Prop) ≤ (Order.succ (Cardinal.mk K)).ord →
      ∀ ix : (Σ _ : Rows, Fin n) ≃ I,
      (∀ b, StrictMono (fun j : Fin n => ix ⟨b,j⟩)) →
      ∃ f : I → (Order.succ (Cardinal.mk K)).ord.ToType, StrictMono f ∧
        ∀ b : Rows, paint (history (fun j => f (ix ⟨b,j⟩)) n (le_refl _)) = k :=
  regular_layout _ (Cardinal.isRegular_succ infiniteK) (Order.lt_succ _) n paint

end W868.CofinalBlocks

#print axioms W868.CofinalBlocks.bounded_small
#print axioms W868.CofinalBlocks.small_predecessors
#print axioms W868.CofinalBlocks.regular_layout
#print axioms W868.CofinalBlocks.successor_layout
