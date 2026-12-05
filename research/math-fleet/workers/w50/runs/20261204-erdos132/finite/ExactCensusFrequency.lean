import EqualityPattern

namespace Erdos132.ExactCensusFrequency

open Finset
open Erdos132.ThirteenCuts (Vertex colour)
open Erdos132.PackedTriangle (Edge)
open Erdos132.EqualityPattern (code radius)
open Erdos132.ExtensionCensus (Plane Encoding occurrences rareCount)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- A complete numbering of the realized lengths makes the canonical frequency transport an equality. -/
theorem exact_of_covered {A : Finset Plane} {n k word : ℕ} (data : Encoding A n k word)
    (all_pairs : ∀ p ∈ A.offDiag, ∃ i < k, dist p.1 p.2=data.length i) :
    (rareDistances A).card=rareCount n k word := by
  classical
  refine Nat.le_antisymm ?_ (Erdos132.ExtensionCensus.frequency_transport data)
  let ids := (List.range k).filter fun i => decide
    (0 < occurrences i (n*(n-1)/2) word ∧ occurrences i (n*(n-1)/2) word ≤ n)
  have subset : rareDistances A ⊆ ids.toFinset.map data.length := by
    intro t ht
    obtain ⟨seen,rare⟩ := mem_filter.mp ht
    obtain ⟨p,within,len⟩ := mem_image.mp seen
    obtain ⟨i,ik,tag⟩ := all_pairs p within
    change dist p.1 p.2=t at len
    have eq : t=data.length i := len.symm.trans tag
    rw [eq] at rare ⊢
    change 1 ≤ (A.offDiag.filter _).card / 2 ∧ (A.offDiag.filter _).card / 2 ≤ A.card at rare
    rw [data.counts i ik,data.size] at rare
    have limits : 0 < occurrences i (n*(n-1)/2) word ∧ occurrences i (n*(n-1)/2) word ≤ n := by omega
    have member : i∈ids := List.mem_filter.mpr ⟨List.mem_range.mpr ik,decide_eq_true limits⟩
    exact mem_map.mpr ⟨i,List.mem_toFinset.mpr member,rfl⟩
  have bound := card_le_card subset
  have distinct : ids.Nodup := List.nodup_range.filter _
  rw [card_map,List.toFinset_card_of_nodup distinct] at bound
  exact bound

theorem exact_pattern {word k : ℕ} (f : Vertex ↪ Plane)
    (pattern : ∀ e g : Edge, code word e=code word g ↔ radius f e=radius f g)
    (bounded : ∀ e : Edge, code word e < k) :
    (rareDistances (univ.map f)).card=rareCount 13 k word := by
  obtain ⟨length,measured⟩ := Erdos132.EqualityPattern.palette_of_pattern word f pattern
  have metric (i j : Vertex) (h : i<j) : dist (f i) (f j)=length (colour word i j) :=
    measured ⟨(i,j),h⟩
  let data := Erdos132.ExtensionCensus.ofRealization word k f length metric
  apply exact_of_covered data
  rintro ⟨x,y⟩ within
  obtain ⟨left,right,ne⟩ := mem_offDiag.mp within
  obtain ⟨i,_,rfl⟩ := mem_map.mp left
  obtain ⟨j,_,rfl⟩ := mem_map.mp right
  have ij : i≠j := fun eq => ne (congrArg f eq)
  rcases lt_or_gt_of_ne ij with small|small
  · exact ⟨colour word i j,bounded ⟨(i,j),small⟩,metric i j small⟩
  · exact ⟨colour word j i,bounded ⟨(j,i),small⟩,(dist_comm _ _).trans (metric j i small)⟩

/-- Every packed word uses at most the eight octal digit values, including words with unused colours. -/
theorem exact_octal (word : ℕ) (f : Vertex ↪ Plane)
    (pattern : ∀ e g : Edge, code word e=code word g ↔ radius f e=radius f g) :
    (rareDistances (univ.map f)).card=rareCount 13 8 word :=
  exact_pattern f pattern (fun _ => Nat.mod_lt _ (by decide))

end Erdos132.ExactCensusFrequency
#print axioms Erdos132.ExactCensusFrequency.exact_of_covered
#print axioms Erdos132.ExactCensusFrequency.exact_pattern
#print axioms Erdos132.ExactCensusFrequency.exact_octal
