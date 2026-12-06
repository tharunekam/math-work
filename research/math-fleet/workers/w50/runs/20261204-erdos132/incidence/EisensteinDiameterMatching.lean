import TransitiveDiameter
import TernaryTerminalStructure
import DiameterCount

namespace Erdos132.EisensteinDiameterMatching

open Finset Erdos132.PlanarGram Erdos132.EisensteinTernary Erdos132.TernaryTerminalStructure
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open Erdos132.TransitiveDiameter (edges)
open scoped Classical

/-- The sole rare length is the ordinary diameter.  Its grade is the last
occupied grade, so its edges are precisely a single partition relation. -/
theorem partition (A : Finset Plane) (site : Plane → Site) (square : ℝ → ℤ)
    (distinct : ∀ x∈A, ∀ y∈A, x≠y → normSq (site x) (site y)≠0)
    (metric : ∀ x∈A, ∀ y∈A, square (dist x y)=normSq (site x) (site y))
    (D : ℝ) (only : rareDistances A={D}) :
    (∀ x∈A, ∀ y∈A, dist x y≤D) ∧
      ∃ k : ℕ, ∀ x∈A, ∀ y∈A, x≠y →
        (dist x y=D ↔ address k (site x)=address k (site y)) := by
  classical
  have rd : D∈rareDistances A := by simp [only]
  have realizedD : D∈realized A := (mem_filter.mp rd).1
  let S := realized A
  have ns : S.Nonempty := ⟨D,realizedD⟩
  let M := S.max' ns
  have memM : M∈S := max'_mem _ _
  obtain ⟨⟨u,v⟩,pair,ed⟩ := mem_image.mp memM
  change dist u v=M at ed
  have positive : 0<M := ed ▸ dist_pos.mpr (mem_offDiag.mp pair).2.2
  have upper (x : Plane) (hx : x∈A) (y : Plane) (hy : y∈A) : dist x y ≤ M := by
    by_cases eq : x=y
    · simpa only [eq,dist_self] using positive.le
    · exact le_max' S _ (mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,eq⟩,rfl⟩)
  have rareM : M∈rareDistances A := mem_filter.mpr ⟨memM,CollinearRare.realized_pos memM,
    Nat.div_le_of_le_mul (DiameterArc.diameter_edges A M positive upper)⟩
  have MD : M=D := by simpa [only] using rareM
  refine ⟨fun x hx y hy => MD ▸ upper x hx y hy,?_⟩
  let G := S.image (fun d => grade (square d))
  have ng : G.Nonempty := ns.image _
  let k := G.max' ng
  have memK : k∈G := max'_mem _ _
  obtain ⟨d,hd,gr⟩ := mem_image.mp memK
  have top (r : ℝ) (hr : r∈realized A) : grade (square r) ≤ k :=
    le_max' G _ (mem_image_of_mem _ hr)
  exact ⟨k,same_parent_iff A site square distinct metric k top ⟨d,hd,gr⟩ D only⟩

/-- No height, multiplicative-rank, or spectrum hypotheses are required for
this necessary condition on a triangular-lattice counterexample. -/
theorem scaled (A : Finset Plane) (site : Plane → Site) (scale : ℝ)
    (positive : 0<scale)
    (metric : ∀ x∈A, ∀ y∈A, ((normSq (site x) (site y) : ℤ) : ℝ)=scale*(dist x y)^2)
    (D : ℝ) (only : rareDistances A={D}) (size : 6≤A.card) :
    pairMultiplicity A D ≤ A.card/2 ∧
    ((∀ x∈A, ((edges A D).filter (fun e => e.1=x)).card ≤ 1) ∨
       ∃ T ⊆ A, T.card=3 ∧ edges A D=T.offDiag) := by
  classical
  have distinct (x : Plane) (hx : x∈A) (y : Plane) (hy : y∈A) (ne : x≠y) :
      normSq (site x) (site y)≠0 := by
    intro hz
    have h := metric x hx y hy
    rw [hz,Int.cast_zero] at h
    exact (mul_pos positive (sq_pos_of_pos (dist_pos.mpr ne))).ne' h.symm
  let square (d : ℝ) : ℤ := ⌊scale*d^2⌋
  have sq (x : Plane) (hx : x∈A) (y : Plane) (hy : y∈A) :
      square (dist x y)=normSq (site x) (site y) := by
    dsimp [square]
    rw [← metric x hx y hy,Int.floor_intCast]
  obtain ⟨upper,k,rule⟩ := partition A site square distinct sq D only
  exact ⟨TransitiveDiameter.half A D (fun x => address k (site x)) size rule upper,
    TransitiveDiameter.matching_or_triangle A D (fun x => address k (site x)) rule upper⟩

end Erdos132.EisensteinDiameterMatching

#print axioms Erdos132.EisensteinDiameterMatching.partition
#print axioms Erdos132.EisensteinDiameterMatching.scaled
