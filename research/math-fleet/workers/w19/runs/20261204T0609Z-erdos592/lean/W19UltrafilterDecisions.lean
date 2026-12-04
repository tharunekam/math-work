/- SPDX-License-Identifier: Apache-2.0
On a full countable limit suborder, every test in a prescribed countable
family eventually agrees with a given full-rank ultrafilter.
-/
import W19BlockAvoidance
namespace W19UltrafilterDecisions
open Ordinal Filter Set
universe u v

theorem stabilize {X : Type u} [LinearOrder X] [WellFoundedLT X] [NoMaxOrder X]
    [Countable X] [Nonempty X] {J : Type v} [Countable J] [Nonempty J]
    (a : Ordinal.{u}) (hX : typeLT X=ω^a) (U : Ultrafilter X)
    (mass : ∀ T∈U, typeLT T=ω^a) (tests : J → Set X) :
    ∃ W : Set X, typeLT W=ω^a ∧ ∀ j, ∃ z∈W, ∀ x∈W, z<x → (x∈tests j ↔ tests j∈U) := by
  classical
  obtain ⟨enum,surj⟩ := exists_surjective_nat J
  let good (j : J) : Set X := {x | x∈tests j ↔ tests j∈U}
  have mem (j : J) : good j∈U := by
    by_cases h : tests j∈U
    · have eq : good j=tests j := by ext; simp [good,h]
      exact eq ▸ h
    · have eq : good j=(tests j)ᶜ := by ext; simp [good,h]
      exact eq ▸ (U.compl_mem_iff_notMem.mpr h)
  let T (n : ℕ) : Set X := {x | ∀ j∈Finset.range (n+1), x∈good (enum j)}
  have large (n : ℕ) : typeLT (T n)=ω^a := by
    apply mass
    exact (Filter.eventually_all_finset _).mpr (fun j _ => mem _)
  have dec : Antitone T := by
    intro n m hn x hx j hj
    exact hx j (Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le (Nat.succ_le_succ hn)))
  obtain ⟨W,_,hW,h⟩ := W19DiagonalSuborders.diagonal hX T dec large
  refine ⟨W,hW,?_⟩
  intro j
  obtain ⟨n,rfl⟩ := surj j
  obtain ⟨z,hz,hcut⟩ := h n
  exact ⟨z,hz,fun x hx hz' => hcut x hx hz' n (Finset.mem_range.mpr (Nat.lt_succ_self n))⟩
end W19UltrafilterDecisions
