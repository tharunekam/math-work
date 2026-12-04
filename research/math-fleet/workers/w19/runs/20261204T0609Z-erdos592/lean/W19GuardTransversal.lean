/- SPDX-License-Identifier: Apache-2.0 -/
import W19PrincipalGuardCenters
import Mathlib.Data.Fin.Tuple.Embedding

/-! A countable ordered transversal for finite guard tuples. Adding the
previously chosen vertex gives the forbidden (k+1)-fold section. -/
namespace W19GuardTransversal
open Ordinal Set W19FiniteGuardGrid

theorem select {V X I : Type} [LinearOrder V] [WellFoundedLT V] [LinearOrder X] [WellFoundedLT X]
    [Countable I] [Nonempty I] (k : ℕ) {a : Ordinal.{0}} (hX : typeLT X = ω^a)
    (g : SimpleGraph V) (c : I → Fin k ↪ V) (p : I → X → V) (inc : ∀ i, StrictMono (p i))
    (linked : ∀ i x t, g.Adj (c i t) (p i x))
    (off : ∀ i j x t, p j x ≠ c i t)
    (small : ∀ d : Fin (k+1) ↪ V, typeLT (common g univ d) < ω^a) :
    ∃ f : I → X, ∀ i j, ¬g.Adj (p i (f i)) (p j (f j)) := by
  classical
  let := Encodable.ofCountable I
  let index (n : ℕ) := (Encodable.decode (α := I) n).getD (Classical.choice ‹Nonempty I›)
  have dec (i : I) : index (Encodable.encode i) = i := by simp [index]
  have someX : Nonempty X := (type_ne_zero_iff_nonempty (r := LT.lt)).mp
    (by rw [hX]; exact opow_ne_zero _ omega0_ne_zero)
  let guard (i j : I) (x : X) := Fin.Embedding.cons (c i) (a := p j x)
    (fun ⟨t,eq⟩ => off i j x t eq.symm)
  have next (n : ℕ) (old : ∀ j : ℕ, j<n → X) :
      ∃ x : X, ∀ j (h : j<n), ¬g.Adj (p (index j) (old j h)) (p (index n) x) := by
    let avoids (j : Fin n) := common g univ (guard (index n) (index j.val) (old j.val j.isLt))
    obtain ⟨f,_,miss⟩ := W19UniformRanks.avoidFinite (p (index n)) (inc _) hX avoids
      (fun _ => small _) Finset.univ
    let x := f (Classical.choice someX)
    refine ⟨x,fun j h adj => ?_⟩
    apply miss _ ⟨j,h⟩ (Finset.mem_univ _)
    exact ⟨mem_univ _,fun t => Fin.cases adj (fun t => linked (index n) x t) t⟩
  choose pick works using next
  let chosen : ℕ → X := Nat.lt_wfRel.wf.fix pick
  have cut {i j : ℕ} (h : i<j) :
      ¬g.Adj (p (index i) (chosen i)) (p (index j) (chosen j)) := by
    have eq : chosen j = pick j (fun i _ => chosen i) := WellFounded.fix_eq _ _ j
    rw [eq]
    exact works j (fun t _ => chosen t) i h
  have all (i j : ℕ) : ¬g.Adj (p (index i) (chosen i)) (p (index j) (chosen j)) := by
    rcases lt_trichotomy i j with h|rfl|h
    · exact cut h
    · exact g.loopless.irrefl _
    · exact fun adj => cut h adj.symm
  refine ⟨fun i => chosen (Encodable.encode i),fun i j => ?_⟩
  simpa only [dec] using all (Encodable.encode i) (Encodable.encode j)
end W19GuardTransversal
