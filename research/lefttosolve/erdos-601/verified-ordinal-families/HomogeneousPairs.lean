import Mathlib.Data.Nat.Nth
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic

namespace OrdinalRay

universe u

/-- One cell of a finite colouring of an infinite subset of the natural numbers is infinite. -/
theorem infinite_colour_cell {C : Type u} [Finite C] (S : Set ℕ) (large : S.Infinite)
    (colour : ℕ → C) : ∃ c : C, {n : ℕ | n ∈ S ∧ colour n = c}.Infinite := by
  classical
  by_contra h
  have small (c : C) : {n : ℕ | n ∈ S ∧ colour n = c}.Finite := by
    by_contra hc
    exact h ⟨c, hc⟩
  apply large
  apply (Set.finite_iUnion small).subset
  intro n hn
  exact Set.mem_iUnion.mpr ⟨colour n, hn, rfl⟩

/-- Infinite Ramsey for pairs with an arbitrary finite palette. The entries of each pair
are read in subsequence order, so no symmetry assumption on the array is needed. -/
theorem homogeneous_pairs {C : Type u} [Finite C] (colour : ℕ → ℕ → C) :
    ∃ (f : ℕ → ℕ) (c : C), Function.Injective f ∧
      ∀ i j, i < j → colour (f i) (f j) = c := by
  classical
  let Reservoir := {S : Set ℕ // S.Infinite}
  let point (S : Reservoir) := S.property.nonempty.choose
  have mem (S : Reservoir) : point S ∈ S.val := S.property.nonempty.choose_spec
  let tail (S : Reservoir) := S.val \ {point S}
  have large (S : Reservoir) : (tail S).Infinite :=
    S.property.sdiff (Set.finite_singleton _)
  let key (S : Reservoir) := (infinite_colour_cell (tail S) (large S) (colour (point S))).choose
  let next (S : Reservoir) : Reservoir :=
    ⟨{n | n ∈ tail S ∧ colour (point S) n = key S},
      (infinite_colour_cell (tail S) (large S) (colour (point S))).choose_spec⟩
  let seq : ℕ → Reservoir := Nat.rec ⟨Set.univ, Set.infinite_univ⟩ (fun _ S => next S)
  have nested : Antitone (fun i => (seq i).val) := by
    apply antitone_nat_of_succ_le
    intro i n hn
    change n ∈ (next (seq i)).val at hn
    exact hn.1.1
  have later (i j : ℕ) (ij : i < j) : point (seq j) ∈ (next (seq i)).val :=
    nested (Nat.succ_le_of_lt ij) (mem (seq j))
  have apart (i j : ℕ) (ij : i < j) : point (seq i) ≠ point (seq j) := by
    intro eq
    exact (later i j ij).1.2 (Set.mem_singleton_iff.mpr eq.symm)
  obtain ⟨c, hc⟩ := infinite_colour_cell Set.univ Set.infinite_univ (fun i => key (seq i))
  let inds := Nat.nth (fun i => i ∈ (Set.univ : Set ℕ) ∧ key (seq i) = c)
  have inc : StrictMono inds := Nat.nth_strictMono hc
  have same (i : ℕ) : key (seq (inds i)) = c := (Nat.nth_mem_of_infinite hc i).2
  refine ⟨fun i => point (seq (inds i)), c, ?_, ?_⟩
  · intro i j eq
    rcases lt_trichotomy i j with h | h | h
    · exact (apart _ _ (inc h) eq).elim
    · exact h
    · exact (apart _ _ (inc h) eq.symm).elim
  · intro i j h
    exact (later _ _ (inc h)).2.trans (same i)

end OrdinalRay

#print axioms OrdinalRay.infinite_colour_cell
#print axioms OrdinalRay.homogeneous_pairs
