import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

/-!
# The maximal eleven-core of a family of blocks

Every candidate critical subfamily lies in the result of peeling blocks with
fewer than eleven neighbors. Feasible budgets for coloring triples are monotone
under removal of pairs, so existence of a critical subfamily is equivalent to the
same tests on the canonically determined maximal core.
-/

namespace E19Critical
abbrev Block := Finset (Fin 11)
abbrev Family := Finset Block

def degree (S : Family) (a : Block) : Nat :=
  ((S.erase a).filter fun b => (a ∩ b).Nonempty).card

def peel (S : Family) : Family := S.filter fun a => 11 ≤ degree S a

def rounds : Nat → Family → Family
  | 0, L => L
  | n+1, L => rounds n (peel L)

def core (L : Family) : Family := rounds L.card L

theorem degree_mono {S T : Family} (h : S ⊆ T) (a : Block) :
    degree S a ≤ degree T a := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨mem,touch⟩ := Finset.mem_filter.mp hx
  obtain ⟨diff,inside⟩ := Finset.mem_erase.mp mem
  exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨diff,h inside⟩,touch⟩

theorem rounds_subset (n : Nat) (L : Family) : rounds n L ⊆ L := by
  induction n generalizing L with
  | zero => exact fun _ h => h
  | succ n ih => exact (ih (peel L)).trans (Finset.filter_subset _ _)

theorem survives {S L : Family} (h : S ⊆ L) (good : ∀ a ∈ S, 11 ≤ degree S a)
    (n : Nat) : S ⊆ rounds n L := by
  induction n generalizing L with
  | zero => exact h
  | succ n ih =>
    apply ih
    exact fun a ha => Finset.mem_filter.mpr ⟨h ha,(good a ha).trans (degree_mono h a)⟩

private theorem stable_rounds (n : Nat) (L : Family) (h : L.card ≤ n) :
    peel (rounds n L) = rounds n L := by
  induction n generalizing L with
  | zero =>
    have empty : L = ∅ := Finset.card_eq_zero.mp (by omega)
    subst L
    change peel (∅ : Family) = ∅
    apply Finset.ext
    intro a
    exact ⟨fun hmem => (Finset.mem_filter.mp hmem).1,
      fun hmem => False.elim (Finset.notMem_empty a hmem)⟩
  | succ n ih =>
    by_cases fixed : peel L = L
    · have all : ∀ k, rounds k L = L := by
        intro k
        induction k with
        | zero => rfl
        | succ k hk => simpa only [rounds,fixed] using hk
      simpa only [all] using fixed
    · have lt : (peel L).card < L.card :=
        Finset.card_lt_card (ssubset_of_subset_of_ne (Finset.filter_subset _ _) fixed)
      exact ih (peel L) (by omega)

theorem core_degree (L : Family) : ∀ a ∈ core L, 11 ≤ degree (core L) a := by
  intro a h
  have stable : peel (core L) = core L := stable_rounds L.card L (le_refl _)
  have member : a ∈ peel (core L) := by simpa only [stable] using h
  exact (Finset.mem_filter.mp member).2

def pairDegree (S : Family) (v : Fin 11) : Nat :=
  (S.filter fun e => e.card = 2 ∧ v ∈ e).card

theorem pairDegree_mono {S T : Family} (inc : S ⊆ T) (v : Fin 11) :
    pairDegree S v ≤ pairDegree T v :=
  Finset.card_le_card (Finset.filter_subset_filter _ inc)

def feasible (L S : Family) : Prop :=
  ∃ (k : Nat) (c : ↑(L.filter fun e => 3 ≤ e.card) → Fin k),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) ∧
    ∀ v : Fin 11, k + pairDegree S v + 1 ≤ 11

theorem feasible_subset {S T : Family} (sub : S ⊆ T) (L : Family) :
    feasible L T → feasible L S := by
  rintro ⟨k,c,valid,bound⟩
  refine ⟨k,c,valid,?_⟩
  intro v
  have small := pairDegree_mono sub v
  have large := bound v
  omega

theorem core_iff (L : Family) :
    (∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      (∀ a ∈ S, 11 ≤ degree S a) ∧ ¬ feasible L S) ↔
    (∀ a ∈ L, 3 ≤ a.card → a ∈ core L) ∧ ¬ feasible L (core L) := by
  constructor
  · rintro ⟨S,sub,triples,minimum,bad⟩
    have keep : S ⊆ core L := survives sub minimum L.card
    exact ⟨fun a ha large => keep (triples a ha large),fun possible => bad (feasible_subset keep L possible)⟩
  · rintro ⟨triples,bad⟩
    exact ⟨core L,rounds_subset L.card L,triples,core_degree L,bad⟩

#print axioms core_iff
end E19Critical

