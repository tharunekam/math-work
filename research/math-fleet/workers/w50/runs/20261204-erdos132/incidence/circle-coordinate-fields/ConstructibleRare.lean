import ConstructibleTower
import FrequencyBudget

namespace Erdos132.ConstructibleRare
open Finset CircleFieldTower ArbitraryFieldRows
open OMA.S_erdos_132 (rareDistances)
open scoped ComplexConjugate Classical

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def chart : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr
noncomputable def planar (A:Finset ℂ) : Finset Plane := A.map chart.toLinearEquiv.toEquiv.toEmbedding

private theorem labels (A:Finset ℂ) :
    (planar A).offDiag.image (fun p => dist p.1 p.2)=
      A.offDiag.image (fun p => dist p.1 p.2) := by
  classical
  ext d
  constructor
  · intro hd
    obtain ⟨⟨x,y⟩,hm,rfl⟩ := mem_image.mp hd
    obtain ⟨xp,yp,ne⟩ := mem_offDiag.mp hm
    obtain ⟨a,ha,rfl⟩ := mem_map.mp xp
    obtain ⟨b,hb,rfl⟩ := mem_map.mp yp
    refine mem_image.mpr ⟨(a,b),mem_offDiag.mpr ⟨ha,hb,fun eq => ne (congrArg chart eq)⟩,?_⟩
    exact (chart.dist_map a b).symm
  · intro hd
    obtain ⟨⟨x,y⟩,hm,rfl⟩ := mem_image.mp hd
    obtain ⟨xa,ya,ne⟩ := mem_offDiag.mp hm
    refine mem_image.mpr ⟨(chart x,chart y),mem_offDiag.mpr
      ⟨mem_map.mpr ⟨x,xa,rfl⟩,mem_map.mpr ⟨y,ya,rfl⟩,fun eq => ne (chart.injective eq)⟩,?_⟩
    exact chart.dist_map x y

/-- Bind the relative geometric bound to the original OMA unordered
positive `rareDistances` in the canonical two-dimensional real plane. -/
theorem from_budget (A B:Finset ℂ) (r:ℕ) (two:2≤A.card)
    (budget:r^2+4*B.card*r+8*(spectrum B).card≤8*(spectrum A).card+2*r) :
    r^2+4*B.card*r+8*(spectrum B).card+8 ≤
      8*(rareDistances (planar A)).card+4*A.card+2*r := by
  have size : (planar A).card=A.card := card_map _
  have z := FrequencyBudget.distinct_lt_rare_add_half (planar A) (size.symm ▸ two)
  rw [labels,size,←actual_card] at z
  omega

/-- Any prescribed lower bound on the canonical rare count follows
when the relative field weight and initial spectrum cross the displayed
finite threshold. -/
theorem relative (A B:Finset ℂ) (Bsub:B⊆A) (two:2≤B.card)
    (n:ℕ) (K:ℕ→IntermediateField ℚ ℂ) (U:ℕ→Finset ℂ) (p:ℕ→ℂ)
    (base:∀x∈B,x∈K 0 ∧ conj x∈K 0) (inc:∀i<n,K i≤K (i+1))
    (stored:∀i<n,U i⊆A) (large:∀i<n,B.card+i≤(U i).card)
    (inside:∀i<n,∀x∈U i,x∈K i) (stable:∀i<n,∀x∈U i,conj x∈K i)
    (active:∀i<n,p i∈A) (no:∀i<n,OutsideQuadratics (K i) (p i))
    (point_mem:∀i<n,p i∈K (i+1)) (conj_mem:∀i<n,conj (p i)∈K (i+1))
    (m:ℕ) (threshold:
      let r:=∑i∈range n,ConstructibleRows.weight (K i) (U i) (p i)
      8*m+4*A.card+2*r ≤ r^2+4*B.card*r+8*(spectrum B).card+8) :
    m≤(rareDistances (planar A)).card := by
  let r:=∑i∈range n,ConstructibleRows.weight (K i) (U i) (p i)
  have stem := ConstructibleTower.relative A B Bsub two n K U p base inc stored large inside
    stable active no point_mem conj_mem
  have cap := from_budget A B r (two.trans (card_le_card Bsub)) stem
  change 8*m+4*A.card+2*r≤r^2+4*B.card*r+8*(spectrum B).card+8 at threshold
  omega

end Erdos132.ConstructibleRare
#print axioms Erdos132.ConstructibleRare.from_budget
#print axioms Erdos132.ConstructibleRare.relative
