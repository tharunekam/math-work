import RigidRareRanks
import EqualityPattern
import CollinearRare

namespace Erdos132.PhysicalRareRanks

open Finset
open Erdos132.ThirteenCuts (Vertex colour)
open Erdos132.PackedTriangle (Edge)
open Erdos132.EqualityPattern (code radius)
open Erdos132.ExtensionCensus (Plane occurrences realized_counts)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open Erdos132.RigidRareRanks (records largerLabels)
open scoped Classical

noncomputable def spectrum (A : Finset Plane) : Finset ℝ :=
  A.offDiag.image (fun p => dist p.1 p.2)

/-- The order of the squared palette and the exact colour frequencies
transport to the physical rank among the distinct attained distances. -/
theorem three_above {r : ℕ × List ℕ} (membership : r∈records)
    (f : Vertex ↪ Plane) (length : ℕ ↪ ℝ)
    (metric : ∀ i j : Vertex, i<j → dist (f i) (f j)=length (colour r.1 i j))
    (bounded : ∀ e : Edge, code r.1 e<r.2.length)
    (squares : ∀ i j : Fin r.2.length, 13<occurrences i.val 78 r.1 →
      r.2.getD i.val 0 < r.2.getD j.val 0 → 0<occurrences j.val 78 r.1 →
      (length i.val)^2 < (length j.val)^2)
    {d : ℝ} (live : d∈spectrum (univ.map f)) (common : d∉rareDistances (univ.map f)) :
    3 ≤ ((spectrum (univ.map f)).filter (fun t => d<t)).card := by
  classical
  let A := univ.map f
  have tag : ∃ i < r.2.length, length i=d := by
    obtain ⟨⟨x,y⟩,within,value⟩ := mem_image.mp live
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp within
    obtain ⟨a,_,rfl⟩ := mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := mem_map.mp hy
    have ab : a≠b := fun eq => ne (congrArg f eq)
    change dist (f a) (f b)=d at value
    rcases lt_or_gt_of_ne ab with lt|gt
    · exact ⟨_,bounded ⟨(a,b),lt⟩,(metric a b lt).symm.trans value⟩
    · exact ⟨_,bounded ⟨(b,a),gt⟩,(metric b a gt).symm.trans ((dist_comm _ _).trans value)⟩
  obtain ⟨i,bound,hd⟩ := tag
  subst d
  have mass : pairMultiplicity A (length i)=occurrences i 78 r.1 := by
    change ((univ.map f).offDiag.filter (fun p => dist p.1 p.2=length i)).card / 2=_
    rw [realized_counts r.1 f length metric]
    omega
  have many : 13<occurrences i 78 r.1 := by
    by_contra! low
    apply common
    refine mem_filter.mpr ⟨live,?_,?_⟩
    · exact Erdos132.CollinearRare.realized_pos live
    · change pairMultiplicity A (length i) ≤ (univ.map f).card
      rw [mass]
      simpa using low
  have attained (j : ℕ) (occ : 0<occurrences j 78 r.1) : length j∈spectrum A := by
    have count := realized_counts r.1 f length metric j
    have positive : 0<((univ.map f).offDiag.filter (fun p => dist p.1 p.2=length j)).card := by omega
    obtain ⟨p,mem⟩ := card_pos.mp positive
    obtain ⟨pair,eq⟩ := mem_filter.mp mem
    exact mem_image.mpr ⟨p,pair,eq⟩
  have nonneg {t : ℝ} (seen : t∈spectrum A) : 0≤t := by
    obtain ⟨⟨x,y⟩,_,eq⟩ := mem_image.mp seen
    change dist x y=t at eq
    exact eq ▸ dist_nonneg
  let ids := largerLabels r i
  have distinct : ids.Nodup := List.nodup_range.filter _
  have subset : ids.toFinset.map length ⊆ (spectrum A).filter (fun t => length i<t) := by
    intro t ht
    obtain ⟨j,listed,rfl⟩ := mem_map.mp ht
    have inside : j ∈ largerLabels r i := List.mem_toFinset.mp listed
    obtain ⟨range_j,row⟩ := List.mem_filter.mp inside
    have jlt := List.mem_range.mp range_j
    have values : r.2.getD i 0<r.2.getD j 0 ∧ 0<occurrences j 78 r.1 := of_decide_eq_true row
    have seen := attained j values.2
    have square := squares ⟨i,bound⟩ ⟨j,jlt⟩ many values.1 values.2
    exact mem_filter.mpr ⟨seen,(sq_lt_sq₀ (nonneg live) (nonneg seen)).mp square⟩
  have card := card_le_card subset
  rw [card_map,List.toFinset_card_of_nodup distinct] at card
  exact (Erdos132.RigidRareRanks.above_heavy membership bound many).trans card

theorem rare_among_highest_three {r : ℕ × List ℕ} (membership : r∈records)
    (f : Vertex ↪ Plane) (length : ℕ ↪ ℝ)
    (metric : ∀ i j : Vertex, i<j → dist (f i) (f j)=length (colour r.1 i j))
    (bounded : ∀ e : Edge, code r.1 e<r.2.length)
    (squares : ∀ i j : Fin r.2.length, 13<occurrences i.val 78 r.1 →
      r.2.getD i.val 0 < r.2.getD j.val 0 → 0<occurrences j.val 78 r.1 →
      (length i.val)^2 < (length j.val)^2)
    {d : ℝ} (live : d∈spectrum (univ.map f)) (rank : ((spectrum (univ.map f)).filter (fun t => d<t)).card≤2) :
    d∈rareDistances (univ.map f) := by
  by_contra common
  have count := three_above membership f length metric bounded squares live common
  omega

end Erdos132.PhysicalRareRanks
#print axioms Erdos132.PhysicalRareRanks.three_above
#print axioms Erdos132.PhysicalRareRanks.rare_among_highest_three
