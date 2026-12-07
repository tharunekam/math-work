import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Find

set_option autoImplicit false
set_option warningAsError true

namespace W868.CoherentSupportRanks

universe u v
variable {V : Type u} {X : Type v}

def level (S : V → Set X) (r : V → X → ℕ) (a : V) (n : ℕ) : Set X :=
  {x | x ∈ S a ∧ r a x ≤ n}

def FiniteLevels (S : V → Set X) (r : V → X → ℕ) : Prop :=
  ∀ a n, (level S r a n).Finite

def Coherent (S : V → Set X) (r : V → X → ℕ) : Prop :=
  ∀ a b, {x | x ∈ S a ∧ x ∈ S b ∧ r a x ≠ r b x}.Finite

def Synchronized (S : V → Set X) (r : V → X → ℕ) : Prop :=
  ∀ a b, ∃ N, ∀ n, N ≤ n → ∀ x, x ∈ S a → x ∈ S b →
    (r a x ≤ n ↔ r b x ≤ n)

private theorem finite_bound {A : Set X} (finite : A.Finite) (f : X → ℕ) :
    ∃ N, ∀ x ∈ A, f x ≤ N := by
  classical
  refine ⟨finite.toFinset.sup f, ?_⟩
  intro x hx
  exact Finset.le_sup (f := f) (finite.mem_toFinset.mpr hx)

theorem synchronized_of_coherent {S : V → Set X} {r : V → X → ℕ}
    (coherent : Coherent S r) : Synchronized S r := by
  intro a b
  obtain ⟨N, bound⟩ := finite_bound (coherent a b) (fun x => max (r a x) (r b x))
  refine ⟨N, ?_⟩
  intro n hn x ha hb
  by_cases equal : r a x = r b x
  · simp only [equal]
  · have bounded := bound x ⟨ha, hb, equal⟩
    have left : r a x ≤ n := le_trans (le_trans (le_max_left _ _) bounded) hn
    have right : r b x ≤ n := le_trans (le_trans (le_max_right _ _) bounded) hn
    exact ⟨fun _ => right, fun _ => left⟩

theorem coherent_of_synchronized {S : V → Set X} {r : V → X → ℕ}
    (finite : FiniteLevels S r) (synchronized : Synchronized S r) :
    Coherent S r := by
  intro a b
  obtain ⟨N, agree⟩ := synchronized a b
  apply (finite a N).subset
  intro x hx
  refine ⟨hx.1, ?_⟩
  by_contra high
  have above : N < r a x := by omega
  rcases lt_trichotomy (r a x) (r b x) with smaller | equal | larger
  · have contradiction := (agree (r a x) (by omega) x hx.1 hx.2.1).mp (le_refl _)
    omega
  · exact hx.2.2 equal
  · have contradiction := (agree (r a x - 1) (by omega) x hx.1 hx.2.1).mpr (by omega)
    omega

theorem coherent_iff_synchronized {S : V → Set X} {r : V → X → ℕ}
    (finite : FiniteLevels S r) :
    Coherent S r ↔ Synchronized S r :=
  ⟨synchronized_of_coherent, coherent_of_synchronized finite⟩

def Exhausts (S : V → Set X) (F : V → ℕ → Set X) : Prop :=
  (∀ a n, (F a n).Finite) ∧
  (∀ a, Monotone (F a)) ∧
  (∀ a n, F a n ⊆ S a) ∧
  (∀ a x, x ∈ S a → ∃ n, x ∈ F a n)

def SynchronizedExhaustion (S : V → Set X) (F : V → ℕ → Set X) : Prop :=
  ∀ a b, ∃ N, ∀ n, N ≤ n → F a n ∩ S b = F b n ∩ S a

private noncomputable def entryTime (S : V → Set X) (F : V → ℕ → Set X)
    (covers : ∀ a x, x ∈ S a → ∃ n, x ∈ F a n) (a : V) (x : X) : ℕ := by
  classical
  exact if hx : x ∈ S a then Nat.find (covers a x hx) else 0

private theorem entryTime_le {S : V → Set X} {F : V → ℕ → Set X}
    (covers : ∀ a x, x ∈ S a → ∃ n, x ∈ F a n)
    (mono : ∀ a, Monotone (F a)) {a : V} {x : X} (hx : x ∈ S a) (n : ℕ) :
    entryTime S F covers a x ≤ n ↔ x ∈ F a n := by
  classical
  unfold entryTime
  split
  next present =>
    constructor
    · intro bound
      exact mono a bound (Nat.find_spec (covers a x present))
    · intro member
      exact Nat.find_min' (covers a x present) member
  next absent =>
    exact False.elim (absent hx)

theorem coherent_ranks_iff_synchronized_exhaustions (S : V → Set X) :
    (∃ r, FiniteLevels S r ∧ Coherent S r) ↔
      ∃ F, Exhausts S F ∧ SynchronizedExhaustion S F := by
  constructor
  · rintro ⟨r, finite, coherent⟩
    refine ⟨level S r, ?_, ?_⟩
    · refine ⟨finite, ?_, ?_, ?_⟩
      · intro a m n bound x hx
        exact ⟨hx.1, le_trans hx.2 bound⟩
      · intro a n x hx
        exact hx.1
      · intro a x hx
        exact ⟨r a x, hx, le_refl _⟩
    · intro a b
      obtain ⟨N, agree⟩ := synchronized_of_coherent coherent a b
      refine ⟨N, ?_⟩
      intro n hn
      ext x
      constructor
      · rintro ⟨⟨ha, bound⟩, hb⟩
        exact ⟨⟨hb, (agree n hn x ha hb).mp bound⟩, ha⟩
      · rintro ⟨⟨hb, bound⟩, ha⟩
        exact ⟨⟨ha, (agree n hn x ha hb).mpr bound⟩, hb⟩
  · rintro ⟨F, ⟨finite, mono, inside, covers⟩, synchronized⟩
    let r := entryTime S F covers
    have levels : ∀ a n, level S r a n = F a n := by
      intro a n
      ext x
      constructor
      · rintro ⟨hx, bound⟩
        exact (entryTime_le covers mono hx n).mp bound
      · intro member
        have hx := inside a n member
        exact ⟨hx, (entryTime_le covers mono hx n).mpr member⟩
    have finiteLevels : FiniteLevels S r := by
      intro a n
      rw [levels]
      exact finite a n
    refine ⟨r, finiteLevels, coherent_of_synchronized finiteLevels ?_⟩
    intro a b
    obtain ⟨N, agree⟩ := synchronized a b
    refine ⟨N, ?_⟩
    intro n hn x ha hb
    change entryTime S F covers a x ≤ n ↔ entryTime S F covers b x ≤ n
    rw [entryTime_le covers mono ha, entryTime_le covers mono hb]
    have same := agree n hn
    constructor
    · intro member
      have pair : x ∈ F a n ∩ S b := ⟨member, hb⟩
      rw [same] at pair
      exact pair.1
    · intro member
      have pair : x ∈ F b n ∩ S a := ⟨member, ha⟩
      rw [← same] at pair
      exact pair.1

end W868.CoherentSupportRanks

#print axioms W868.CoherentSupportRanks.synchronized_of_coherent
#print axioms W868.CoherentSupportRanks.coherent_of_synchronized
#print axioms W868.CoherentSupportRanks.coherent_iff_synchronized
#print axioms W868.CoherentSupportRanks.coherent_ranks_iff_synchronized_exhaustions
