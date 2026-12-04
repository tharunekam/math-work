/- SPDX-License-Identifier: Apache-2.0
A fourth code chosen using a finite coloring of two numerical physical
leaf positions still collapses on an actual full copy of the height-three
ordinal. Each word can use its own codebook for each clock color.
-/
import W19TernaryGapProjection
import W19OmegaTrace
import W19StableUltrafilter
import W19NeighborhoodPruning
namespace W19ClockGapProjection
open W19TernaryGapProjection W19FirstRunGraph W19OmegaRows W19OmegaTrace
open Filter Set Ordinal
noncomputable section
local instance : LinearOrder (Nest ℕ 3) := levelOrder 3
local instance : WellFoundedLT (Nest ℕ 3) := levelWF 3
private theorem monochrome {C : Type u} [Finite C] (color : ℕ→ℕ→C) :
    ∃ (f : ℕ→ℕ) (b : C),StrictMono f ∧ ∀i j,i<j → color (f i) (f j)=b := by
  let U := Filter.hyperfilter ℕ
  have findRow (a : ℕ) : ∃ b : C,∀ᶠ j in (U : Filter ℕ),color a j=b :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall (fun j=>⟨color a j,rfl⟩))
  choose bc good using findRow
  obtain ⟨b,hb⟩ : ∃ b : C,∀ᶠ i in (U : Filter ℕ),bc i=b :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall (fun i=>⟨bc i,rfl⟩))
  let P (i : ℕ) := bc i=b
  let R (i j : ℕ) := i<j ∧ color i j=b
  obtain ⟨f,_,pairs⟩ := exists_seq_of_forall_finset_exists P R (by
    intro s mem
    have later : ∀ᶠ j in (U : Filter ℕ),∀ i∈s,R i j := by
      apply (eventually_all_finset s).mpr
      intro i hi
      have bound : ∀ᶠ j in (U : Filter ℕ),i<j := Nat.hyperfilter_le_atTop (eventually_gt_atTop i)
      have row := good i
      rw [show bc i=b from mem i hi] at row
      exact bound.and row
    exact (hb.and later).exists)
  exact ⟨f,b,fun _ _ h=>(pairs _ _ h).1,fun i j h=>(pairs i j h).2⟩

/-- Every noninitial emitted code belongs to the local ternary codebook
selected by the common clock-color of two physical leaf numbers of x. -/
def ClockCoded {C : Type u} (clock : ℕ→ℕ→C) (v : Nest ℕ 3→Vertex)
    (code : Nest ℕ 3→C→Fin 3→Fin 4) := ∀ x n k,
    seen (v x) n=true → (v x).leaf n=some k →
      ∃ m∈leaves 3 x,m<n ∧ n∈leaves 3 x ∧ ∃ j,k=code x (clock m n) j

/-- Any physical serialization at this order type admits the same conclusion
when all its clocks can be constrained to every infinite numerical reservoir. -/
theorem full_of_support {C : Type u} [Finite C] (clock : ℕ→ℕ→C) (v : Nest ℕ 3→Vertex)
    (code : Nest ℕ 3→C→Fin 3→Fin 4) (support : Nest ℕ 3→Set ℕ)
    (reservoir : ∀ f : ℕ→ℕ,StrictMono f → ∃ E : Nest ℕ 3→Nest ℕ 3,
      StrictMono E ∧ ∀ x,support (E x)⊆Set.range f)
    (coded : ∀ x n k,seen (v x) n=true → (v x).leaf n=some k →
      ∃m∈support x,m<n ∧ n∈support x ∧ ∃ j,k=code x (clock m n) j) :
    ∃ S : Set (Nest ℕ 3),typeLT S=rank 3 ∧ ∀x∈S,∀y∈S,¬Adj (v x) (v y) := by
  obtain ⟨f,b,mono,pattern⟩ := monochrome clock
  obtain ⟨E,increasing,inside⟩ := reservoir f mono
  have thin (x : Nest ℕ 3) : Ternary (v (E x)) := by
    have omits : ¬Function.Surjective (code (E x) b) := by
      intro onto
      have le := Fintype.card_le_of_surjective _ onto
      simp at le
    obtain ⟨k,miss⟩ := Classical.not_forall.mp omits
    refine ⟨k,?_⟩
    rintro ⟨n,prior,present⟩
    obtain ⟨m,hm,lt,hn,j,eq⟩ := coded _ _ _ prior present
    obtain ⟨i,mi'⟩ := inside x hm
    obtain ⟨l,nl'⟩ := inside x hn
    have mi := mi'.symm
    have nl := nl'.symm
    have il : i<l := mono.lt_iff_lt.mp (mi ▸ nl ▸ lt)
    rw [mi,nl,pattern i l il] at eq
    exact miss ⟨j,eq.symm⟩
  obtain ⟨I,hi,ind⟩ := full_independent ((ω : Ordinal.{0})^(3 : Ordinal.{0})) (level_type 3)
    (fun x=>v (E x)) thin
  refine ⟨E '' I,?_,?_⟩
  · let g (x : I) : E '' I := ⟨E x,⟨x,x.2,rfl⟩⟩
    have low := W19NeighborhoodPruning.monoBound g (fun _ _ h=>increasing h)
    exact ((type_set_le _).trans (level_type 3).le).antisymm (hi.ge.trans low)
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact ind x hx y hy

theorem full {C : Type u} [Finite C] (clock : ℕ→ℕ→C) (v : Nest ℕ 3→Vertex)
    (code : Nest ℕ 3→C→Fin 3→Fin 4) (coded : ClockCoded clock v code) :
    ∃ S : Set (Nest ℕ 3),typeLT S=rank 3 ∧ ∀x∈S,∀y∈S,¬Adj (v x) (v y) := by
  apply full_of_support clock v code (fun x=>{y | y∈leaves 3 x}) _ coded
  intro f hf
  refine ⟨fun x=>(walk f 3 0 x).2,walk_mono f hf 3 0,?_⟩
  intro x y hy
  obtain ⟨k,_,_,eq⟩ := (walk_interval f hf 3 0 x).2.2 _ hy
  exact ⟨k,eq.symm⟩

end
end W19ClockGapProjection
