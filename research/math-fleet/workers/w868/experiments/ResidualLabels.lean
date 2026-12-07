import Mathlib.Data.Set.Countable
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Find

set_option autoImplicit false
set_option warningAsError true

namespace W868.ResidualLabels

universe u v
variable {L : Type u} {γ : Type v}

abbrev Code (γ : Type v) := Σ n : ℕ, (Fin n → Bool) → γ

def initialSegment (h : L → ℕ → Bool) (n : ℕ) (x : L) : Fin n → Bool :=
  fun j => h x j.val

def label (h : L → ℕ → Bool) (c : Code γ) (x : L) : γ :=
  c.2 (initialSegment h c.1 x)

theorem countable_labels [Countable γ] (h : L → ℕ → Bool) :
    (Set.range (label (γ := γ) h)).Countable :=
  Set.countable_range _

private theorem finite_prefix {s : Finset L} {h : L → ℕ → Bool}
    (injective : Set.InjOn h (↑s : Set L)) :
    ∃ n, Function.Injective (fun x : ↥s => initialSegment h n x.val) := by
  classical
  let index (p : ↥s × ↥s) : ℕ :=
    if d : ∃ i, h p.1.val i ≠ h p.2.val i then Nat.find d else 0
  let top := (Finset.univ : Finset (↥s × ↥s)).sup index + 1
  refine ⟨top, ?_⟩
  intro a b agree
  by_contra ne
  have diff : ∃ i, h a.val i ≠ h b.val i := by
    by_contra absent
    apply ne
    apply Subtype.ext
    apply injective a.property b.property
    funext i
    exact Classical.byContradiction (fun hi => absent ⟨i, hi⟩)
  have mismatch : h a.val (index (a, b)) ≠ h b.val (index (a, b)) := by
    have chosen : index (a, b) = Nat.find diff := by
      unfold index
      split
      next _ => rfl
      next absent => exact (absent diff).elim
    rw [chosen]
    exact Nat.find_spec diff
  have le := Finset.le_sup (f := index) (Finset.mem_univ (a, b))
  have bound : index (a, b) < top := Nat.lt_succ_of_le le
  exact mismatch (congrFun agree ⟨index (a, b), bound⟩)

theorem exists_label [Inhabited γ] (h : L → ℕ → Bool) (s : Finset L)
    (injective : Set.InjOn h (↑s : Set L)) (values : L → γ) :
    ∃ c : Code γ, ∀ x ∈ s, label h c x = values x := by
  classical
  obtain ⟨n, unique⟩ := finite_prefix injective
  let key (x : ↥s) := initialSegment h n x.val
  let palette (t : Fin n → Bool) : γ :=
    if found : ∃ y : ↥s, key y = t then values (Classical.choose found).val else default
  refine ⟨⟨n, palette⟩, ?_⟩
  intro x hx
  let a : ↥s := ⟨x, hx⟩
  have found : ∃ y : ↥s, key y = key a := ⟨a, rfl⟩
  change palette (key a) = values x
  unfold palette
  split
  next yes =>
    have same : Classical.choose yes = a := unique (Classical.choose_spec yes)
    exact congrArg (fun y : ↥s => values y.val) same
  next absent => exact (absent found).elim

theorem countable_family_for_supports [Countable γ] [Inhabited γ] {E : Type*}
    (S : E → Set L) (h : L → ℕ → Bool) (injective : ∀ e, Set.InjOn h (S e)) :
    ∃ F : Set (L → γ), F.Countable ∧
      ∀ e (s : Finset L), (↑s : Set L) ⊆ S e → ∀ values : L → γ,
        ∃ f ∈ F, ∀ x ∈ s, f x = values x := by
  refine ⟨Set.range (label h), countable_labels h, ?_⟩
  intro e s inside values
  obtain ⟨c, fits⟩ := exists_label h s ((injective e).mono inside) values
  exact ⟨label h c, ⟨c, rfl⟩, fits⟩

end W868.ResidualLabels

#print axioms W868.ResidualLabels.countable_labels
#print axioms W868.ResidualLabels.exists_label
#print axioms W868.ResidualLabels.countable_family_for_supports
