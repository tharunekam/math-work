/- SPDX-License-Identifier: Apache-2.0 -/
import W19PairRamsey
import W19CubicRowRankGap

namespace W97CubicRankOrientation
open Ordinal Set W97CubicForwardProfiles W97CubicRowRankGap
noncomputable section

/-- Some vertex of source piece i sees a section of rank at least κ^j
in destination piece j, where κ is the order type of the alphabet. -/
def Heavy (G : SimpleGraph Host) (A : ℕ → Set Host) (i j : ℕ) : Prop :=
  ∃ x ∈ A i, typeLT (Row j) ≤ typeLT (neighborSection G (A j) x)

/-- Any prescribed independent pieces of rank at least κ^(j+j) in a
counterexample admit an increasing sequence uniformly oriented by Heavy. -/
theorem homogeneous_heavy (G : SimpleGraph Host)
    (noFull : ¬ ∃ S : Set Host, G.IsIndepSet S ∧ typeLT S = target)
    (A : ℕ → Set Host) (room : ∀ j, typeLT (Row (j+j)) ≤ typeLT (A j))
    (within : ∀ j, G.IsIndepSet (A j)) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      ((∀ i j, i < j → Heavy G A (f i) (f j)) ∨
       (∀ i j, i < j → Heavy G A (f j) (f i))) := by
  obtain ⟨g,inc,forward | noForward⟩ := W97PairRamsey.homogeneous_pairs (Heavy G A)
  · exact ⟨g,fun _ _ h => inc _ _ h,Or.inl forward⟩
  · obtain ⟨r,hr,backward | noBackward⟩ := W97PairRamsey.homogeneous_pairs
      (fun i j => Heavy G A (g j) (g i))
    · exact ⟨fun i => g (r i),fun _ _ h => inc _ _ (hr _ _ h),Or.inr backward⟩
    · let f (i : ℕ) := g (r i)
      have hf : StrictMono f := fun _ _ h => inc _ _ (hr _ _ h)
      have quiet (i j : ℕ) (hij : i ≠ j) : ¬ Heavy G A (f i) (f j) := by
        rcases lt_or_gt_of_ne hij with h | h
        · exact noForward _ _ (hr _ _ h)
        · exact noBackward j i h
      obtain ⟨S,_,ind,full⟩ := independent_of_row_rank_gap G (fun i => A (f i)) f f
        (fun n => ⟨n,hf.id_le n⟩) (fun j => room (f j)) (fun j => within (f j))
        (fun i j hij x hx => lt_of_not_ge (fun ge => quiet i j hij ⟨x,hx,ge⟩))
      exact (noFull ⟨S,ind,full⟩).elim

/-- In a triangle-free cubic counterexample the pieces may be taken in the
physical word-length blocks 4j. Each piece in that block contains a copy of
the (2j)-th row, and the comparison threshold in destination j is the j-th row. -/
theorem physical_homogeneous_heavy (G : SimpleGraph Host) (free : G.CliqueFree 3)
    (noFull : ¬ ∃ S : Set Host, G.IsIndepSet S ∧ typeLT S = target) :
    ∃ A : ℕ → Set Host,
      (∀ j, A j ⊆ range (point ((j+j)+(j+j)))) ∧
      (∀ j, typeLT (Row (j+j)) ≤ typeLT (A j)) ∧
      (∀ j, G.IsIndepSet (A j)) ∧
      ∃ f : ℕ → ℕ, StrictMono f ∧
        ((∀ i j, i < j → Heavy G A (f i) (f j)) ∨
         (∀ i j, i < j → Heavy G A (f j) (f i))) := by
  classical
  choose d hd ind using fun j : ℕ => independent_blocks G free (j+j)
  let e (j : ℕ) (x : Row (j+j)) : Host := point ((j+j)+(j+j)) (d j x)
  let A (j : ℕ) : Set Host := range (e j)
  have physical (j : ℕ) : A j ⊆ range (point ((j+j)+(j+j))) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨d j x,rfl⟩
  have room (j : ℕ) : typeLT (Row (j+j)) ≤ typeLT (A j) := by
    let incl (x : Row (j+j)) : A j := ⟨e j x,x,rfl⟩
    exact W19NeighborhoodPruning.monoBound incl (fun _ _ h => point_mono _ (hd j h))
  have within (j : ℕ) : G.IsIndepSet (A j) := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ _
    exact ind j x y
  exact ⟨A,physical,room,within,homogeneous_heavy G noFull A room within⟩

end
end W97CubicRankOrientation
