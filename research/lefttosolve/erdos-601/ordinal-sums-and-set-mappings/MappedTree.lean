import TreeRequests

/-! Tree labels may coincide between branches. Injectivity inside each terminal fiber
suffices to preserve arbitrarily many positive requests in a rayless graph. -/

namespace OrdinalRay.RankTree

universe u
variable {V : Type u}

/-- Infinite preimages at an individual leaf imply infinite images. Separate
branches may use the same vertices in the ambient graph. -/
def leafInj : (t : RankTree) → (t.Point → V) → Prop
  | .leaf, e => Function.Injective e
  | .node f, e => ∀ n, leafInj (f n) (fun x => e ⟨n,x⟩)

theorem leafInj_comp {W : Type*} (t : RankTree) (e : t.Point → V) (f : V ↪ W)
    (h : t.leafInj e) : t.leafInj (f ∘ e) := by
  induction t with
  | leaf => exact f.injective.comp h
  | node g ih =>
    intro n
    exact ih n (fun x => e ⟨n,x⟩) (h n)

theorem image_large (t : RankTree) (e : t.Point → V) (proper : t.leafInj e)
    (A : Set V) (pos : t.Positive (e ⁻¹' A)) : A.Infinite := by
  induction t with
  | leaf =>
    intro fin
    exact pos (fin.preimage (show Function.Injective e from proper).injOn)
  | node f ih =>
    change {n : ℕ | (f n).Positive ((fun x => e ⟨n,x⟩) ⁻¹' A)}.Infinite at pos
    obtain ⟨n, hn⟩ := pos.nonempty
    exact ih n (fun x => e ⟨n,x⟩) (proper n) hn

structure Mapped (V : Type u) where
  shape : RankTree
  label : shape.Point → V
  proper : shape.leafInj label
  address : List ℕ

namespace Mapped

def child : Mapped V → ℕ → Mapped V
  | ⟨.leaf, e, h, path⟩, n => ⟨.leaf, e, h, n :: path⟩
  | ⟨.node f, e, h, path⟩, n => ⟨f n, (fun x => e ⟨n,x⟩), h n, n :: path⟩

def system (V : Type u) : RankedRequests V (Mapped V) where
  positive i A := i.shape.Positive (i.label ⁻¹' A)
  mono := by
    intro i A B sub pos
    exact i.shape.positive_mono (fun _ h => sub h) pos
  union i A B := i.shape.positive_union (i.label ⁻¹' A) (i.label ⁻¹' B)
  infinite i A pos := i.shape.image_large i.label i.proper A pos
  leaf i := i.shape = .leaf
  region i := Set.range i.label
  child := child
  injective_child := by
    rintro ⟨t,e,h,p⟩ _ n m eq
    cases t <;> exact (List.cons.inj (congrArg Mapped.address eq)).1
  terminal := by
    rintro ⟨t,e,proper,p⟩ leaf A
    cases t with
    | node f => cases leaf
    | leaf =>
      change (e ⁻¹' A).Infinite ↔ (A ∩ Set.range e).Infinite
      constructor
      · intro big
        apply (big.image (show Function.Injective e from proper).injOn).mono
        rintro _ ⟨x,hx,rfl⟩
        exact ⟨hx, ⟨x,rfl⟩⟩
      · exact fun h => h.preimage'
  branch := by
    rintro ⟨t,e,proper,p⟩ internal A
    cases t with
    | leaf => exact (internal rfl).elim
    | node f => exact Iff.rfl
  below i j := Task.Below i.shape j.shape
  wf := InvImage.wf Mapped.shape Task.shape_wf
  descends := by
    rintro ⟨t,e,proper,p⟩ internal n
    cases t with
    | leaf => exact (internal rfl).elim
    | node f => exact Task.Below.direct f n

theorem independent_positive (t : RankTree) (label : t.Point → V) (proper : t.leafInj label)
    (G : SimpleGraph V) (hr : ¬ HasRay G) :
    ∃ S : Set V, G.IsIndepSet S ∧ t.Positive (label ⁻¹' S) := by
  let root : Mapped V := ⟨t, label, proper, []⟩
  exact (system V).independent_positive G hr root t.positive_univ

end Mapped
end OrdinalRay.RankTree

#print axioms OrdinalRay.RankTree.leafInj_comp
#print axioms OrdinalRay.RankTree.image_large
#print axioms OrdinalRay.RankTree.Mapped.system
#print axioms OrdinalRay.RankTree.Mapped.independent_positive
