import IndexedModel

namespace EricksonFamily.Indexed

open Finset

variable {L R T : Nat → Nat → Prop}
variable {V W C D : Type} [Fintype V] [Fintype W] [Fintype C] [Fintype D]

private def joinEdge (a : Model L V C) (b : Model R W D) :
    V ⊕ W → V ⊕ W → Option (C ⊕ (D ⊕ (V × W)))
  | .inl u, .inl v => (a.edge u v).map Sum.inl
  | .inr u, .inr v => (b.edge u v).map (Sum.inr ∘ Sum.inl)
  | .inl u, .inr v => some (.inr (.inr (u,v)))
  | .inr v, .inl u => some (.inr (.inr (u,v)))

private def joinPalette (a : Model L V C) (b : Model R W D) (S : Finset (V ⊕ W)) :
    Finset (C ⊕ (D ⊕ (V × W))) :=
  (a.palette S.toLeft).disjSum ((b.palette S.toRight).disjSum (S.toLeft ×ˢ S.toRight))

private theorem join_mem (a : Model L V C) (b : Model R W D) (S : Finset (V ⊕ W))
    (z : C ⊕ (D ⊕ (V × W))) : z ∈ joinPalette a b S ↔
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ joinEdge a b u v = some z := by
  constructor
  · intro h
    cases z with
    | inl k =>
      have hk := (a.mem S.toLeft k).mp (Finset.inl_mem_disjSum.mp h)
      obtain ⟨u,hu,v,hv,diff,edge⟩ := hk
      exact ⟨.inl u,Finset.mem_toLeft.mp hu,.inl v,Finset.mem_toLeft.mp hv,
        fun eq => diff (Sum.inl.inj eq),by simp [joinEdge,edge]⟩
    | inr k =>
      have hk := Finset.inr_mem_disjSum.mp h
      cases k with
      | inl l =>
        obtain ⟨u,hu,v,hv,diff,edge⟩ :=
          (b.mem S.toRight l).mp (Finset.inl_mem_disjSum.mp hk)
        exact ⟨.inr u,Finset.mem_toRight.mp hu,.inr v,Finset.mem_toRight.mp hv,
          fun eq => diff (Sum.inr.inj eq),by simp [joinEdge,edge]⟩
      | inr xy =>
        have mem := Finset.mem_product.mp (Finset.inr_mem_disjSum.mp hk)
        exact ⟨.inl xy.1,Finset.mem_toLeft.mp mem.1,.inr xy.2,
          Finset.mem_toRight.mp mem.2,by simp,rfl⟩
  · rintro ⟨u,hu,v,hv,diff,edge⟩
    cases u with
    | inl u =>
      cases v with
      | inl v =>
        obtain ⟨k,hk⟩ := a.colored u v (fun eq => diff (congrArg Sum.inl eq))
        simp only [joinEdge,hk,Option.map_some,Option.some.injEq] at edge
        subst z
        apply Finset.inl_mem_disjSum.mpr
        exact (a.mem _ _).mpr ⟨u,Finset.mem_toLeft.mpr hu,v,Finset.mem_toLeft.mpr hv,
          fun eq => diff (congrArg Sum.inl eq),hk⟩
      | inr v =>
        change some (Sum.inr (Sum.inr (u,v))) = some z at edge
        have eq := Option.some.inj edge
        subst z
        exact Finset.inr_mem_disjSum.mpr (Finset.inr_mem_disjSum.mpr
          (Finset.mem_product.mpr ⟨Finset.mem_toLeft.mpr hu,Finset.mem_toRight.mpr hv⟩))
    | inr u =>
      cases v with
      | inl v =>
        change some (Sum.inr (Sum.inr (v,u))) = some z at edge
        have eq := Option.some.inj edge
        subst z
        exact Finset.inr_mem_disjSum.mpr (Finset.inr_mem_disjSum.mpr
          (Finset.mem_product.mpr ⟨Finset.mem_toLeft.mpr hv,Finset.mem_toRight.mpr hu⟩))
      | inr v =>
        obtain ⟨k,hk⟩ := b.colored u v (fun eq => diff (congrArg Sum.inr eq))
        simp only [joinEdge,hk,Option.map_some,Function.comp_apply,Option.some.injEq] at edge
        subst z
        exact Finset.inr_mem_disjSum.mpr (Finset.inl_mem_disjSum.mpr
          ((b.mem _ _).mpr ⟨u,Finset.mem_toRight.mpr hu,v,Finset.mem_toRight.mpr hv,
            fun eq => diff (congrArg Sum.inr eq),hk⟩))

/-- Keep internal colors disjoint and give each cross edge its own color. -/
def join (a : Model L V C) (b : Model R W D)
    (closed : ∀ {n k m l}, L n k → R m l → T (n+m) (k+l+n*m)) : Model T (V ⊕ W) (C ⊕ (D ⊕ (V × W))) where
  edge := joinEdge a b
  symm := by
    intro u v
    cases u with
    | inl u =>
      cases v with
      | inl v => exact congrArg (Option.map Sum.inl) (a.symm u v)
      | inr v => rfl
    | inr u =>
      cases v with
      | inl v => rfl
      | inr v => exact congrArg (Option.map (Sum.inr ∘ Sum.inl)) (b.symm u v)
  colored := by
    intro u v ne
    cases u with
    | inl u =>
      cases v with
      | inl v =>
        obtain ⟨k,h⟩ := a.colored u v (fun eq => ne (congrArg Sum.inl eq))
        exact ⟨.inl k,by simp [joinEdge,h]⟩
      | inr v => exact ⟨.inr (.inr (u,v)),rfl⟩
    | inr u =>
      cases v with
      | inl v => exact ⟨.inr (.inr (v,u)),rfl⟩
      | inr v =>
        obtain ⟨k,h⟩ := b.colored u v (fun eq => ne (congrArg Sum.inr eq))
        exact ⟨.inr (.inl k),by simp [joinEdge,h]⟩
  palette := joinPalette a b
  mem := join_mem a b
  full := by simp [joinPalette,a.full,b.full]
  spec := by
    intro S
    have h := closed (a.spec S.toLeft) (b.spec S.toRight)
    rw [Finset.card_toLeft_add_card_toRight] at h
    simpa only [joinPalette,Finset.card_disjSum,Finset.card_product,Nat.add_assoc] using h

end EricksonFamily.Indexed
