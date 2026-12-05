prelude
import Init.Core

/-! Formal justification of synchronous arc pruning and of the geometry grouping
used for the projective native-host compatibility relation. -/
namespace NativeHostArc

universe u v w

abbrev Domains (ι : Type u) (α : Type v) := ι → α → Prop

def prune {ι : Type u} {α : Type v}
    (C : ι → α → ι → α → Prop) (D : Domains ι α) : Domains ι α :=
  fun i a => D i a ∧ ∀ j, j ≠ i → Exists (fun b => D j b ∧ C i a j b)

def rounds {ι : Type u} {α : Type v}
    (C : ι → α → ι → α → Prop) (D : Domains ι α) : Nat → Domains ι α
  | 0 => D
  | Nat.succ n => prune C (rounds C D n)

def imageDomain {ι : Type u} {α : Type v} {γ : Type w}
    (shape : ι → α → γ) (D : Domains ι α) : Domains ι γ :=
  fun i g => Exists (fun a => D i a ∧ shape i a = g)

theorem rounds_subset {ι : Type u} {α : Type v}
    (C : ι → α → ι → α → Prop) (D : Domains ι α) (n : Nat) :
    ∀ i a, rounds C D n i a → D i a :=
  Nat.rec (motive := fun k => ∀ i a, rounds C D k i a → D i a)
    (fun _ _ h => h) (fun _ ih i a h => ih i a h.1) n

/-- A simultaneous choice survives every finite number of rounds. -/
theorem choice_survives {ι : Type u} {α : Type v}
    (C : ι → α → ι → α → Prop) (D : Domains ι α) (f : ι → α)
    (initial : ∀ i, D i (f i)) (compatible : ∀ i j, j ≠ i → C i (f i) j (f j))
    (n : Nat) : ∀ i, rounds C D n i (f i) :=
  Nat.rec (motive := fun k => ∀ i, rounds C D k i (f i)) initial
    (fun _ ih i => And.intro (ih i) (fun j h => Exists.intro (f j) ⟨ih j, compatible i j h⟩)) n

/-- When the relation depends only on geometry, pruning signed candidates
equals pruning geometries and retaining the original representatives of
each surviving geometry. This identity holds after every finite round. -/
theorem group_exact {ι : Type u} {α : Type v} {γ : Type w}
    (shape : ι → α → γ) (C : ι → γ → ι → γ → Prop) (D : Domains ι α)
    (n : Nat) : ∀ i a,
    rounds (fun k x j y => C k (shape k x) j (shape j y)) D n i a ↔
      D i a ∧ rounds C (imageDomain shape D) n i (shape i a) :=
  Nat.rec (motive := fun k => ∀ i a,
    rounds (fun j x l y => C j (shape j x) l (shape l y)) D k i a ↔
      D i a ∧ rounds C (imageDomain shape D) k i (shape i a))
    (fun _ a => Iff.intro (fun h => ⟨h, Exists.intro a ⟨h, rfl⟩⟩) (fun h => h.1))
    (fun k ih i a => Iff.intro
      (fun h =>
        ⟨((ih i a).mp h.1).1, ((ih i a).mp h.1).2,
          fun j different => (h.2 j different).elim fun b h' =>
            Exists.intro (shape j b) ⟨((ih j b).mp h'.1).2, h'.2⟩⟩)
      (fun h =>
        ⟨(ih i a).mpr ⟨h.1, h.2.1⟩,
          fun j different => (h.2.2 j different).elim fun g hg =>
            (rounds_subset C (imageDomain shape D) k j g hg.1).elim fun b hb =>
              Exists.intro b ⟨(ih j b).mpr ⟨hb.1, hb.2.symm ▸ hg.1⟩,
                Eq.mpr (congrArg (fun value => C i (shape i a) j value) hb.2) hg.2⟩⟩)) n

/-- An empty geometry domain at one compulsory support excludes every
simultaneous signed choice compatible on all pairs of supports. -/
theorem empty_geometry_excludes_choice {ι : Type u} {α : Type v} {γ : Type w}
    (shape : ι → α → γ) (C : ι → γ → ι → γ → Prop) (D : Domains ι α)
    (n : Nat) (i : ι) (empty : ∀ g, ¬ rounds C (imageDomain shape D) n i g) :
    ¬ Exists (fun f : ι → α => (∀ j, D j (f j)) ∧
      ∀ j k, k ≠ j → C j (shape j (f j)) k (shape k (f k))) :=
  fun ex => ex.elim fun f facts =>
    empty (shape i (f i)) ((group_exact shape C D n i (f i)).mp
      (choice_survives (fun j x k y => C j (shape j x) k (shape k y))
        D f facts.1 facts.2 n i)).2

#print axioms rounds_subset
#print axioms choice_survives
#print axioms group_exact
#print axioms empty_geometry_excludes_choice

end NativeHostArc
