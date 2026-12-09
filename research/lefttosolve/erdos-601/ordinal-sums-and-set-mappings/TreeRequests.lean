import RankTree
import RankedLimit

/-! A countably branching tree ideal as a family of ranked requests in one ambient graph. -/

namespace OrdinalRay.RankTree

universe u

/-- A node remembers its injection into the original vertex set. Prefix labels
distinguish siblings even when their abstract shapes agree. -/
structure Task (V : Type u) where
  shape : RankTree
  embed : shape.Point ↪ V
  address : List ℕ

namespace Task

variable {V : Type u}

private def fiber (f : ℕ → RankTree) (n : ℕ) : (f n).Point ↪ (node f).Point where
  toFun x := ⟨n,x⟩
  inj' := by
    intro x y he
    exact eq_of_heq (Sigma.mk.inj he).2

def child : Task V → ℕ → Task V
  | ⟨.leaf, e, p⟩, n => ⟨.leaf, e, n :: p⟩
  | ⟨.node f, e, p⟩, n => ⟨f n, (fiber f n).trans e, n :: p⟩

inductive Below : RankTree → RankTree → Prop
  | direct (f : ℕ → RankTree) (n : ℕ) : Below (f n) (.node f)

theorem shape_wf : WellFounded Below := by
  constructor
  intro t
  induction t with
  | leaf =>
    constructor
    intro s h
    cases h
  | node f ih =>
    constructor
    intro s h
    cases h with
    | direct _ n => exact ih n

private theorem image_preimage_large {X : Type} (e : X ↪ V) (A : Set V) :
    (e ⁻¹' A).Infinite ↔ (A ∩ Set.range e).Infinite := by
  have image_eq : e '' (e ⁻¹' A) = A ∩ Set.range e := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, ⟨y, rfl⟩⟩
    · rintro ⟨hx, y, rfl⟩
      exact ⟨y, hx, rfl⟩
  rw [← image_eq]
  exact (Set.infinite_image_iff e.injective.injOn).symm

/-- Request i is positive exactly when its embedded points in A are positive
for the recursively defined ideal on its shape. -/
def requests (V : Type u) : RankedRequests V (Task V) where
  positive i A := i.shape.Positive (i.embed ⁻¹' A)
  mono := by
    intro i A B sub pos
    exact i.shape.positive_mono (fun _ h => sub h) pos
  union i A B := i.shape.positive_union (i.embed ⁻¹' A) (i.embed ⁻¹' B)
  infinite i A pos := by
    intro fin
    exact i.shape.positive_infinite _ pos (fin.preimage i.embed.injective.injOn)
  leaf i := i.shape = .leaf
  region i := Set.range i.embed
  child := child
  injective_child := by
    rintro ⟨t,e,p⟩ _ n m eq
    cases t <;> exact (List.cons.inj (congrArg Task.address eq)).1
  terminal := by
    rintro ⟨t,e,p⟩ h A
    cases t with
    | leaf => exact image_preimage_large e A
    | node f => cases h
  branch := by
    rintro ⟨t,e,p⟩ h A
    cases t with
    | leaf => exact (h rfl).elim
    | node f => exact Iff.rfl
  below i j := Below i.shape j.shape
  wf := InvImage.wf Task.shape shape_wf
  descends := by
    rintro ⟨t,e,p⟩ h n
    cases t with
    | leaf => exact (h rfl).elim
    | node f => exact Below.direct f n

end Task

/-- Every countably branching well-founded tree of infinite terminal fibers
admits a positive independent subset in every rayless graph on its points. -/
theorem independent_positive_tree (t : RankTree) (G : SimpleGraph t.Point) (hr : ¬ HasRay G) :
    ∃ A : Set t.Point, G.IsIndepSet A ∧ t.Positive A := by
  let root : Task t.Point := ⟨t, Function.Embedding.refl _, []⟩
  exact (Task.requests t.Point).independent_positive G hr root t.positive_univ

end OrdinalRay.RankTree

#print axioms OrdinalRay.RankTree.Task.shape_wf
#print axioms OrdinalRay.RankTree.Task.requests
#print axioms OrdinalRay.RankTree.independent_positive_tree
