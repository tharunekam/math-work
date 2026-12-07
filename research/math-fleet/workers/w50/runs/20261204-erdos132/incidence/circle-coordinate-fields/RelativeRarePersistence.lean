import FrequentInsertion
import FixedBaseRelativeBudget

namespace Erdos132.RelativeRarePersistence
open Finset CircleFieldStep CircleFieldTower ArbitraryFieldRows
open ConstructibleRare (chart planar)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical ComplexConjugate

private theorem chart_row (B : Finset ℂ) (p : ℂ) (d : ℝ) :
    (FrequentInsertion.row (planar B) (chart p) d).card =
      (B.filter (fun z => dist p z=d)).card := by
  classical
  let e := chart.toLinearEquiv.toEquiv.toEmbedding
  have eq : FrequentInsertion.row (planar B) (chart p) d =
      (B.filter (fun z => dist p z=d)).map e := by
    ext y
    constructor
    · intro hy
      obtain ⟨yb,dy⟩ := mem_filter.mp hy
      obtain ⟨z,zb,rfl⟩ := mem_map.mp yb
      refine mem_map.mpr ⟨z,mem_filter.mpr ⟨zb,?_⟩,rfl⟩
      exact (chart.dist_map p z).symm.trans dy
    · intro hy
      obtain ⟨z,hm,rfl⟩ := mem_map.mp hy
      obtain ⟨zb,dz⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨mem_map.mpr ⟨z,zb,rfl⟩,(chart.dist_map p z).trans dz⟩
  rw [eq,card_map]

theorem outside {K : IntermediateField ℚ ℂ} {p : ℂ}
    (no : OutsideQuadratics K p) : p ∉ K := by
  intro pk
  apply no
  refine ⟨0,⟨-p^2,K.neg_mem (K.pow_mem pk 2)⟩,?_⟩
  change p^2+0*p+(-p^2)=0
  ring

theorem label_known (K : IntermediateField ℚ ℂ) (B : Finset ℂ)
    (bk : ∀ x ∈ B, x ∈ K) (ck : ∀ x ∈ B, conj x ∈ K)
    {d : ℝ} (hd : d ∈ FrequentInsertion.labels (planar B)) : ((d^2:ℝ):ℂ) ∈ K := by
  change d ∈ (planar B).offDiag.image (fun t => dist t.1 t.2) at hd
  rw [ConstructibleRare.labels] at hd
  obtain ⟨⟨x,y⟩,pair,rfl⟩ := mem_image.mp hd
  obtain ⟨xb,yb,_⟩ := mem_offDiag.mp pair
  change value x y ∈ K
  have formula : value x y=(x-y)*(conj x-conj y) := by
    rw [value,dist_eq_norm,Complex.sq_norm,←Complex.mul_conj,map_sub]
  rw [formula]
  exact K.mul_mem (K.sub_mem (bk _ xb) (bk _ yb)) (K.sub_mem (ck _ xb) (ck _ yb))

theorem row_at_most_two (K : IntermediateField ℚ ℂ) (B : Finset ℂ) (p : ℂ)
    (no : OutsideQuadratics K p) (bk : ∀ x ∈ B, x ∈ K) (ck : ∀ x ∈ B, conj x ∈ K)
    (d : ℝ) : (FrequentInsertion.row (planar B) (chart p) d).card ≤ 2 := by
  rw [chart_row]
  refine (card_le_card ?_).trans (row_two K B p ((d^2:ℝ):ℂ) (outside no) bk ck)
  intro x hx
  obtain ⟨xb,dx⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨xb,by simp only [value,dx]⟩

/-- The canonical set of popular lengths can only decrease in a
nonquadratic one-site extension. This is an inclusion of actual
real-valued labels, even when old labels become rare. -/
theorem popular_mono_insert (K : IntermediateField ℚ ℂ) (B : Finset ℂ) (p : ℂ) (large : 1 ≤ B.card)
    (no : OutsideQuadratics K p) (bk : ∀ x ∈ B, x ∈ K) (ck : ∀ x ∈ B, conj x ∈ K) :
    FrequentInsertion.popular (planar (insert p B)) ⊆ FrequentInsertion.popular (planar B) := by
  classical
  have setEq : planar (insert p B) = insert (chart p) (planar B) := by
    simp [planar]
  rw [setEq]
  have out := outside no
  have absent : chart p ∉ planar B := by
    intro mem
    obtain ⟨x,hx,eq⟩ := mem_map.mp mem
    have same : x=p := chart.injective eq
    exact out (same ▸ bk x hx)
  have size : (planar B).card = B.card := card_map _
  apply FrequentInsertion.popular_subset _ _ absent (by omega)
  · exact row_at_most_two K B p no bk ck
  · intro d hd
    have known := label_known K B bk ck hd
    rw [chart_row]
    apply le_trans _ (old_one K B p no bk ck)
    apply card_le_card
    intro z hz
    obtain ⟨zb,dz⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨zb,?_⟩
    simpa only [value,dz] using known

theorem tower (s : ℕ) (U : ℕ → Finset ℂ) (K : ℕ → IntermediateField ℚ ℂ) (p : ℕ → ℂ)
    (initial : 1 ≤ (U 0).card) (step : ∀ j < s, U (j+1)=insert (p j) (U j))
    (no : ∀ j < s, OutsideQuadratics (K j) (p j))
    (bk : ∀ j < s, ∀ x ∈ U j, x ∈ K j) (ck : ∀ j < s, ∀ x ∈ U j, conj x ∈ K j) :
    (rareDistances (planar (U 0))).card + (spectrum (U s)).card ≤
      (rareDistances (planar (U s))).card + (spectrum (U 0)).card := by
  classical
  have chain (j : ℕ) (js : j ≤ s) : (U j).Nonempty ∧
      FrequentInsertion.popular (planar (U j)) ⊆ FrequentInsertion.popular (planar (U 0)) := by
    induction j with
    | zero => exact ⟨card_pos.mp initial,Subset.rfl⟩
    | succ j ih =>
      have lt : j<s := by omega
      obtain ⟨positive,old⟩ := ih (by omega)
      rw [step j lt]
      exact ⟨⟨p j,mem_insert_self _ _⟩,(popular_mono_insert (K j) (U j) (p j) (card_pos.mpr positive)
        (no j lt) (bk j lt) (ck j lt)).trans old⟩
  have sub := card_le_card (chain s le_rfl).2
  have zero := FrequentInsertion.partition (planar (U 0))
  have terminal := FrequentInsertion.partition (planar (U s))
  have sz (S : Finset ℂ) : (FrequentInsertion.labels (planar S)).card=(spectrum S).card := by
    unfold FrequentInsertion.labels
    rw [ConstructibleRare.labels,actual_card]
  rw [sz] at zero terminal
  omega

/-- For a tower with no additional ambient sites, the full sharp
weighted distance increment is inherited by the canonical rare count. -/
theorem weighted (s : ℕ) (U : ℕ → Finset ℂ) (K : ℕ → IntermediateField ℚ ℂ)
    (p : ℕ → ℂ) (two : 2 ≤ (U 0).card)
    (step : ∀ j < s, U (j+1)=insert (p j) (U j))
    (no : ∀ j < s, OutsideQuadratics (K j) (p j))
    (bk : ∀ j < s, ∀ x ∈ U j, x ∈ K j) (ck : ∀ j < s, ∀ x ∈ U j, conj x ∈ K j) :
    (rareDistances (planar (U 0))).card + s*(U 0).card+RelativeMirrorBudget.triangular s ≤
      (rareDistances (planar (U s))).card+
        (∑ j ∈ range s, RelativeMirrorBudget.debit (K j) (U j) (p j))*BaseReflectionCapacity.capacity (U 0) := by
  have grow := tower s U K p (by omega) step no bk ck
  have distances := FixedBaseRelativeBudget.distances s U K p two step no bk ck
  omega

end Erdos132.RelativeRarePersistence
#print axioms Erdos132.RelativeRarePersistence.popular_mono_insert
#print axioms Erdos132.RelativeRarePersistence.tower
#print axioms Erdos132.RelativeRarePersistence.weighted
