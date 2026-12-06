import PhysicalRareRanks
import ThirteenOrbitGeometry

namespace Erdos132.ThirteenHighestDistances

open Finset
open Erdos132.ThirteenCuts (Vertex colour)
open Erdos132.PackedTriangle (Edge)
open Erdos132.EqualityPattern (code radius)
open Erdos132.ExtensionCensus (Plane occurrences)
open Erdos132.ThirteenWordOrbit (Covered representative)
open Erdos132.RhombusPolarization (Realizes key Agrees)
open Erdos132.PhysicalRareRanks (spectrum)
open Erdos132.RigidRareRanks (records)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

private def Ordered (word : ℕ) (marks : List ℕ) (v : ℕ→ℝ) : Prop :=
  ∀ i j : Fin marks.length, 13 < occurrences i.val 78 word → marks.getD i.val 0 < marks.getD j.val 0 →
    0 < occurrences j.val 78 word → v i.val < v j.val

private theorem from_agreement {word : ℕ} {marks : List ℕ} {v : ℕ→ℝ}
    (agree : Agrees v marks) (positive : 0 < v 0) (den : 0 < marks.getD 0 0) : Ordered word marks v := by
  intro i j _ diff _
  have hi := agree i
  have hj := agree j
  have cast : (marks.getD i.val 0 : ℝ)<(marks.getD j.val 0 : ℝ) := by exact_mod_cast diff
  have larger := mul_lt_mul_of_pos_right cast positive
  have denpos : (0:ℝ) < marks.getD 0 0 := by exact_mod_cast den
  by_contra! reversed
  have nonnegative := mul_nonneg denpos.le (sub_nonneg.mpr reversed)
  nlinarith only [hi,hj,larger,nonnegative]

private theorem for_named (i : Fin 325) (f : Vertex ↪ Plane) (v : ℕ→ℝ)
    (real : Realizes (representative i) f v) :
    ∃ marks : List ℕ, (representative i,marks)∈records ∧ Ordered (representative i) marks v := by
  by_cases a : i=124
  · subst i
    refine ⟨[3,1,4,7,9,12,13],?_,?_⟩
    · change (Erdos132.ThirteenExceptionalPencils.word124,_)∈records
      simp [records]
    · change Realizes Erdos132.ThirteenExceptionalPencils.word124 f v at real
      have m := real 0 1
      have tag : key Erdos132.ThirteenExceptionalPencils.word124 0 1=0 := by decide
      rw [tag] at m
      have pos : 0 < v 0 := m ▸ sq_pos_of_pos (dist_pos.mpr (f.injective.ne (by decide)))
      exact from_agreement (Erdos132.ThirteenExceptionalPencils.orbit124 f v real) pos (by decide)
  by_cases b : i=151
  · subst i
    let marks : List ℕ := [3,2,1,1,1,4]
    refine ⟨marks,by simp [records,marks],?_⟩
    change Realizes Erdos132.ThirteenExceptionalPencils.word151 f v at real
    obtain ⟨pos,h0,h1,_,h5,_⟩ := Erdos132.ThirteenExceptionalPencils.orbit151 f v real
    have sole : ∀ c : Fin 6, 13 < occurrences c.val 78 (representative 151) → c=4 := by decide
    have above : ∀ c : Fin 6, marks.getD 4 0 < marks.getD c.val 0 → c=0 ∨ c=1 ∨ c=5 := by decide
    intro c j heavy increase _
    have eq := sole c heavy
    subst c
    rcases above j increase with e|e|e <;> subst j
    · change v 4 < v 0
      linarith
    · change v 4 < v 1
      linarith
    · change v 4 < v 5
      linarith
  by_cases c : i=213
  · subst i
    refine ⟨[1,1,1,1,1,1,1],by simp [records],?_⟩
    have low : ∀ j : Fin 7, occurrences j.val 78 (representative 213)≤13 := by decide
    intro j _ heavy
    exact ((Nat.not_lt_of_ge (low j)) heavy).elim
  by_cases d : i=214
  · subst i
    refine ⟨[1,1,1,1,1,1],by simp [records],?_⟩
    have low : ∀ j : Fin 6, occurrences j.val 78 (representative 214)≤13 := by decide
    intro j _ heavy
    exact ((Nat.not_lt_of_ge (low j)) heavy).elim
  obtain ⟨ratios,h⟩ := Erdos132.ThirteenFullRigidity.classified i a b c d
  refine ⟨ratios,?_,?_⟩
  · simp only [records,List.mem_cons]
    exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · obtain ⟨s,pos,law⟩ := Erdos132.ThirteenFullRigidity.scaled h f v real
    intro x y _ diff _
    rw [law x,law y]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast diff) pos

/-- Among the 325 named thirteen-site equality classes, every realized physical
distance with at most two larger realized lengths is rare. -/
theorem top_three {word : ℕ} (covered : Covered word) (f : Vertex ↪ Plane)
    (physical : ∀ e g : Edge, code word e=code word g ↔ radius f e=radius f g)
    {d : ℝ} (live : d∈spectrum (univ.map f))
    (rank : ((spectrum (univ.map f)).filter (fun t => d < t)).card≤2) :
    d∈rareDistances (univ.map f) := by
  classical
  obtain ⟨i,σ,_,matching⟩ := Erdos132.ThirteenWordOrbit.measured_representative covered f physical
  let g := σ.toEmbedding.trans f
  obtain ⟨length,measured⟩ := Erdos132.EqualityPattern.palette_of_pattern (representative i) g matching
  have metric (a b : Vertex) (ab : a < b) : dist (g a) (g b)=length (colour (representative i) a b) :=
    measured ⟨(a,b),ab⟩
  obtain ⟨v,real,palette⟩ := Erdos132.RhombusPolarization.from_palette g length metric
  obtain ⟨marks,mem,order⟩ := for_named i g v real
  have width := Erdos132.RigidRareRanks.width mem
  have measuredOrder (a b : Fin marks.length) (heavy : 13 < occurrences a.val 78 (representative i))
      (increase : marks.getD a.val 0 < marks.getD b.val 0) (present : 0 < occurrences b.val 78 (representative i)) :
      (length a.val)^2<(length b.val)^2 := by
    calc
      (length a.val)^2=v a.val := (palette _ (a.isLt.trans_le width)).symm
      _ < v b.val := order a b heavy increase present
      _=(length b.val)^2 := palette _ (b.isLt.trans_le width)
  have same : univ.map g=univ.map f := Erdos132.ReindexedPattern.same_sites σ f
  have rare : d∈rareDistances (univ.map g) :=
    Erdos132.PhysicalRareRanks.rare_among_highest_three mem g length metric
      (fun e => Erdos132.RigidRareRanks.bounded mem e.property) measuredOrder
      (same.symm ▸ live) (same.symm ▸ rank)
  rwa [same] at rare

end Erdos132.ThirteenHighestDistances
#print axioms Erdos132.ThirteenHighestDistances.top_three
