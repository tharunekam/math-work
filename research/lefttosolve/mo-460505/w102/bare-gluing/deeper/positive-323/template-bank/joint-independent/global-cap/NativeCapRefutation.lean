prelude
import Init.Core

/-! Soundness of asynchronous arc pruning and exhaustive branching. -/
namespace NativeCapRefutation

universe u v
abbrev Domain (ι : Type u) (α : Type v) := ι → α → Prop

def Fits {ι : Type u} {α : Type v} (C : ι → α → ι → α → Prop)
    (Good : (ι → α) → Prop) (D : Domain ι α) (f : ι → α) : Prop :=
  (∀ i, D i (f i)) ∧ (∀ i j, i ≠ j → C i (f i) j (f j)) ∧ Good f

def arc {ι : Type u} {α : Type v} (C : ι → α → ι → α → Prop)
    (D : Domain ι α) (i j : ι) : Domain ι α :=
  fun k a => D k a ∧ (k = i → Exists (fun b => D j b ∧ C k a j b))

def pin {ι : Type u} {α : Type v} (D : Domain ι α) (i : ι) (a : α) : Domain ι α :=
  fun k b => D k b ∧ (k = i → b = a)

theorem fits_arc {ι : Type u} {α : Type v} {C : ι → α → ι → α → Prop}
    {Good : (ι → α) → Prop} {D : Domain ι α} {f : ι → α} {i j : ι}
    (h : Fits C Good D f) (different : i ≠ j) : Fits C Good (arc C D i j) f :=
  ⟨fun k => ⟨h.1 k, fun hk =>
      ⟨f j, h.1 j, h.2.1 k j (fun e => different (hk.symm.trans e))⟩⟩,
    h.2⟩

theorem fits_own_pin {ι : Type u} {α : Type v} {C : ι → α → ι → α → Prop}
    {Good : (ι → α) → Prop} {D : Domain ι α} {f : ι → α}
    (h : Fits C Good D f) (i : ι) : Fits C Good (pin D i (f i)) f :=
  ⟨fun k => ⟨h.1 k, fun e => congrArg f e⟩, h.2⟩

/-- A certificate can select one ordered arc, apply a proved restriction,
or branch on every remaining value of a compulsory support. -/
inductive Refutation {ι : Type u} {α : Type v}
    (C : ι → α → ι → α → Prop) (Good : (ι → α) → Prop) : Domain ι α → Prop where
  | empty {D : Domain ι α} (i : ι) (noRow : ∀ a, ¬ D i a) : Refutation C Good D
  | restrictArc {D : Domain ι α} (i j : ι) (distinct : i ≠ j)
      (child : Refutation C Good (arc C D i j)) : Refutation C Good D
  | necessary {D E : Domain ι α} (keep : ∀ f, Fits C Good D f → ∀ i, E i (f i))
      (child : Refutation C Good E) : Refutation C Good D
  | split {D : Domain ι α} (i : ι)
      (every : ∀ a, D i a → Refutation C Good (pin D i a)) : Refutation C Good D

theorem refutation_sound {ι : Type u} {α : Type v} {C : ι → α → ι → α → Prop}
    {Good : (ι → α) → Prop} {D : Domain ι α} (cert : Refutation C Good D) :
    ∀ f, ¬ Fits C Good D f := by
  induction cert with
  | empty i noRow =>
    exact fun f hf => noRow (f i) (hf.1 i)
  | restrictArc i j distinct child ih =>
    exact fun f hf => ih f (fits_arc hf distinct)
  | necessary keep child ih =>
    exact fun f hf => ih f ⟨keep f hf, hf.2⟩
  | split i every ih =>
    exact fun f hf => ih (f i) (hf.1 i) f (fits_own_pin hf i)

#print axioms fits_arc
#print axioms fits_own_pin
#print axioms refutation_sound

end NativeCapRefutation
