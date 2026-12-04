/- SPDX-License-Identifier: Apache-2.0
The same sparse numerical clock may serve every terminal of a finite tree.
Two subsets of its physical terminal times choose their actual nonfinal
owner-run ends independently, including after joining neighboring subtrees.
-/
import W19OmegaSuccessorLabels
namespace W19OmegaGlobalCuts
open Set W19OmegaRootCuts
noncomputable section

def tick (f : ℕ → ℕ) (i k : ℕ) := f (3*i+k)

theorem after {f : ℕ → ℕ} (hf : StrictMono f) {d : ℕ} (h : 0<d) (i : ℕ) :
    tick f i 0<tick f i d := hf (by omega)

theorem before {f : ℕ → ℕ} (hf : StrictMono f) {i j d : ℕ} (h : i<j) (hd : d<3) :
    tick f i d<tick f j 0 := hf (by omega)

def stream (f : ℕ → ℕ) (d : ℕ) (S : Set ℕ) := (fun i => tick f i d) '' S

theorem cut_iff {f : ℕ → ℕ} (hf : StrictMono f) {T J : Set ℕ} (sub : J⊆T)
    (later : ∀ i∈J, ∃ j∈T,i<j) {d : ℕ} (hd : 0<d) (hd' : d<3) (i : ℕ) :
    Cut (stream f 0 T) (stream f d J) (tick f i 0) ↔ i∈J := by
  constructor
  · rintro ⟨_,_,⟨j,hj,rfl⟩,ij,first,_⟩
    rcases lt_trichotomy i j with less|rfl|greater
    · have opp := first _ ⟨j,sub hj,rfl⟩ (before hf less (by decide : 0<3))
      exact (not_lt_of_ge (after hf hd j).le opp).elim
    · exact hj
    · exact (not_lt_of_ge (before hf greater hd').le ij).elim
  · intro hi
    obtain ⟨j,hj,hij⟩ := later i hi
    refine ⟨⟨i,sub hi,rfl⟩,_,⟨i,hi,rfl⟩,after hf hd _,?_,_,⟨j,hj,rfl⟩,before hf hij hd'⟩
    rintro _ ⟨k,_,rfl⟩ h
    have hl := hf.lt_iff_lt.mp h
    exact before hf (by omega : i<k) hd'

theorem disjoint {f : ℕ → ℕ} (hf : StrictMono f) {a b : ℕ} (ha : a<3) (hb : b<3)
    (hne : a≠b) (A B : Set ℕ) : Disjoint (stream f a A) (stream f b B) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨i,_,rfl⟩ ⟨j,_,eq⟩
  have h := hf.injective eq
  change 3*j+b=3*i+a at h
  omega

/-- One common spare final terminal suffices for every earlier local mark.
The opponent sets are actual finite words whenever the input clock is finite. -/
theorem two_views {f : ℕ → ℕ} (hf : StrictMono f) {T J K : Set ℕ} (jsub : J⊆T) (ksub : K⊆T)
    {last : ℕ} (hlast : last∈T) (jlast : ∀ i∈J,i<last) (klast : ∀ i∈K,i<last) :
    Disjoint (stream f 0 T) (stream f 1 J) ∧ Disjoint (stream f 0 T) (stream f 2 K) ∧
      Disjoint (stream f 1 J) (stream f 2 K) ∧
      (∀ i, Cut (stream f 0 T) (stream f 1 J) (tick f i 0) ↔ i∈J) ∧
      ∀ i, Cut (stream f 0 T) (stream f 2 K) (tick f i 0) ↔ i∈K := by
  exact ⟨disjoint hf (by decide) (by decide) (by decide) _ _,
    disjoint hf (by decide) (by decide) (by decide) _ _,
    disjoint hf (by decide) (by decide) (by decide) _ _,
    cut_iff hf jsub (fun i h => ⟨last,hlast,jlast i h⟩) (by decide) (by decide),
    cut_iff hf ksub (fun i h => ⟨last,hlast,klast i h⟩) (by decide) (by decide)⟩
end
end W19OmegaGlobalCuts
