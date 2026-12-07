import Mathlib

namespace Erdos132.CyclicGapBlocks
open Finset
open scoped Classical

/-- The forward distance between labelled gaps in a finite cycle. -/
def forward (n i j : ℤ) : ℤ := if i≤j then j-i else j-i+n

/-- All starts are labeled from 0 to n−1, with one chosen start normalized
to zero. Pairwise-intersecting blocks of k consecutive gaps have ≤k starts. -/
theorem uniform_intersecting (n k : ℤ) (S : Finset ℤ) (kpos : 0<k)
    (large : 2*k≤n) (valid : ∀i∈S,0≤i ∧ i<n) (base : 0∈S)
    (meet : ∀i∈S,∀j∈S, ∃x : ℤ,0≤x ∧ x<n ∧ forward n i x<k ∧ forward n j x<k) :
    S.card≤k.toNat := by
  classical
  let offset (i : ℤ) := if i<k then i else i-n
  have bound (i : ℤ) (hi : i∈S) : -k<offset i ∧ offset i<k := by
    obtain ⟨x,x₀,xn,zi,ix⟩ := meet 0 base i hi
    obtain ⟨i₀,iN⟩ := valid i hi
    simp only [forward,if_pos x₀] at zi
    dsimp [offset,forward] at *
    split <;> split at ix <;> omega
  have incompatible {i j : ℤ} (iS : i∈S) (jS : j∈S) : offset i+k≠offset j := by
    intro eq
    obtain ⟨x,x₀,xn,ix,jx⟩ := meet i iS j jS
    obtain ⟨i₀,inN⟩ := valid i iS
    obtain ⟨j₀,jnN⟩ := valid j jS
    dsimp [offset] at eq
    dsimp [forward] at ix jx
    split at eq <;> split at eq <;> split at ix <;> split at jx <;> omega
  have offset_inj : Set.InjOn offset (↑S : Set ℤ) := by
    intro i hi j hj eq
    obtain ⟨lo,up⟩ := valid i hi
    obtain ⟨lo',up'⟩ := valid j hj
    dsimp [offset] at eq
    split at eq <;> split at eq <;> omega
  let f (i : ℤ) := if offset i<0 then offset i+k else offset i
  have image_in : S.image f⊆Finset.Ico 0 k := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have lim := bound i hi
    apply Finset.mem_Ico.mpr
    dsimp [f]
    split <;> omega
  have inj : Set.InjOn f (↑S : Set ℤ) := by
    intro i hi j hj eq
    by_cases p : offset i<0
    · by_cases q : offset j<0
      · simp only [f,if_pos p,if_pos q] at eq
        exact offset_inj hi hj (by omega)
      · simp only [f,if_pos p,if_neg q] at eq
        exact False.elim ((incompatible hi hj) eq)
    · by_cases q : offset j<0
      · simp only [f,if_neg p,if_pos q] at eq
        exact False.elim ((incompatible hj hi) eq.symm)
      · simp only [f,if_neg p,if_neg q] at eq
        exact offset_inj hi hj eq
  have h := card_le_card image_in
  rw [card_image_of_injOn inj,Int.card_Ico,sub_zero] at h
  exact h

/-- If each selected gap interval holds more than half the angular mass,
two selected intervals necessarily share an elementary gap. The measures
may be arbitrary nonnegative real numbers. -/
theorem heavy_blocks (n k : ℤ) (S : Finset ℤ) (weight : ℤ→ℝ) (kpos : 0<k)
    (large : 2*k≤n) (valid : ∀i∈S,0≤i ∧ i<n) (base : 0∈S)
    (positive : ∀j∈Finset.Ico 0 n,0≤weight j)
    (heavy : ∀i∈S, (∑x∈Finset.Ico 0 n,weight x) <
      2*∑x∈(Finset.Ico 0 n).filter (fun z=>forward n i z<k),weight x) :
    S.card≤k.toNat := by
  classical
  apply uniform_intersecting n k S kpos large valid base
  intro i hi j hj
  let U := Finset.Ico 0 n
  let X := U.filter (fun x=>forward n i x<k)
  let Y := U.filter (fun x=>forward n j x<k)
  by_contra none
  have dis : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨inside,one⟩ := mem_filter.mp hx
    obtain ⟨lb,ub⟩ := mem_Ico.mp inside
    exact none ⟨x,lb,ub,one,(mem_filter.mp hy).2⟩
  have sub : X∪Y⊆U := union_subset (filter_subset _ _) (filter_subset _ _)
  have ub : ∑x∈X∪Y,weight x≤∑x∈U,weight x :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun x hx _=>positive x hx)
  rw [Finset.sum_union dis] at ub
  have h₁ : (∑x∈U,weight x)<2*∑x∈X,weight x := heavy i hi
  have h₂ : (∑x∈U,weight x)<2*∑x∈Y,weight x := heavy j hj
  linarith

end Erdos132.CyclicGapBlocks
#print axioms Erdos132.CyclicGapBlocks.uniform_intersecting
#print axioms Erdos132.CyclicGapBlocks.heavy_blocks
