import SingerCore
import FormalConjectures.ErdosProblems.«1191»

/-!
# A 64-mark Sidon set

The six affine Singer blocks in `SingerCore` have distinct unordered sums.
The following transfers that certificate to the finite set of their coordinates.
-/

namespace SidonSingerWitness

def coordinates : List ℕ := SidonSingerCore.coordinates

def marks : Finset ℕ := coordinates.toFinset

theorem card_marks : marks.card = 64 :=
  (List.toFinset_card_of_nodup SidonSingerCore.distinct_coordinates).trans
    SidonSingerCore.length_coordinates

theorem isSidon_marks : IsSidon (marks : Set ℕ) := by
  intro a ha c hc b hb d hd hsum
  have hmem {x : ℕ} (hx : x ∈ (marks : Set ℕ)) : x ∈ SidonSingerCore.coordinates :=
    List.mem_toFinset.mp hx
  exact SidonSingerCore.unique_unordered_sums a (hmem ha) c (hmem hc)
    b (hmem hb) d (hmem hd) hsum

end SidonSingerWitness
