import CircleGrid
import CircleHalfSlope

open Finset Set
open scoped BigOperators

namespace Erdos132.CircleGapCount

noncomputable section

def ratio (q : ℕ × ℕ) : ℝ := (q.2 : ℝ)/(q.1 : ℝ)

/-- Secants on disjoint subintervals of a strictly convex graph have different slopes. -/
theorem separated_secants {D : Set ℝ} {f : ℝ → ℝ} (convex : StrictConvexOn ℝ D f)
    {a b c d : ℝ} (ha : a∈D) (hb : b∈D) (hc : c∈D) (hd : d∈D)
    (hab : a<b) (hbc : b≤c) (hcd : c<d) :
    (f b-f a)/(b-a) < (f d-f c)/(d-c) := by
  rcases hbc.eq_or_lt with h | h
  · subst c
    exact convex.slope_strict_mono_adjacent ha hd hab hcd
  · exact (convex.slope_strict_mono_adjacent ha hc hab h).trans
      (convex.slope_strict_mono_adjacent hb hd h hcd)

/-- Convert injective slopes of actual edge indices into the lattice deficit bound. -/
theorem outer_walk {ι : Type*} [Fintype ι] (step : ι → ℕ × ℕ)
    (positive : ∀ i, 0<(step i).1 ∧ 0<(step i).2)
    (unique : Function.Injective (fun i => ratio (step i))) :
    6*Fintype.card ι ≤ (∑ i, ((step i).1+(step i).2))+18 := by
  classical
  have inj : Function.Injective step := fun i j h => unique (congrArg ratio h)
  let S := (Finset.univ : Finset ι).image step
  have hpos : ∀ q ∈ S, 0<q.1 ∧ 0<q.2 := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    exact positive i
  have diagonals : (1,1) ∈ S → (2,2) ∉ S := by
    intro h1 h2
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h1
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h2
    have hratio : ratio (step i) = ratio (step j) := by rw [hi,hj]; norm_num [ratio]
    have err : ((1,1) : ℕ × ℕ) = (2,2) := hi.symm.trans ((congrArg step (unique hratio)).trans hj)
    norm_num at err
  have card : S.card=Fintype.card ι := by
    change (Finset.univ.image step).card = _
    rw [Finset.card_image_of_injective _ inj, Finset.card_univ]
  have total : (∑ q ∈ S, (q.1+q.2)) = ∑ i, ((step i).1+(step i).2) := by
    unfold S
    apply Finset.sum_image
    intro i hi j hj eq
    exact inj eq
  have h := Erdos132.CircleGrid.outer_arc S hpos diagonals
  rwa [card,total] at h

/-- A nonzero quadratic cannot contain three different witnesses on one cosine half-period. -/
theorem at_most_two_witnesses {ι : Type*} (short : Finset ι) (c : ι → ℝ)
    (A b : ℝ) (hb : b≠0)
    (roots : ∀ i∈short, Erdos132.CircleHalfSlope.quad A b (c i)=0)
    (inj : Set.InjOn c (↑short : Set ι)) : short.card ≤ 2 := by
  classical
  by_contra! count
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := Finset.two_lt_card.mp count
  have neq₁ : c i ≠ c j := fun eq => hij (inj hi hj eq)
  have neq₂ : c j ≠ c k := fun eq => hjk (inj hj hk eq)
  have eq := Erdos132.CircleHalfSlope.at_most_two_roots A b _ _ _ hb
    (roots i hi) (roots j hj) (roots k hk) neq₁ neq₂
  exact hik (inj hi hk eq)

/-- A half that contains at most two horizontal increments of size two has the
required total horizontal variation. -/
theorem inner_walk {ι : Type*} [Fintype ι] (width : ι → ℕ) (positive : ∀ i, 2 ≤ width i)
    (few : (Finset.univ.filter (fun i => width i=2)).card ≤ 2) :
    3*Fintype.card ι ≤ (∑ i, width i)+2 := by
  classical
  let S := Finset.univ.filter (fun i => width i=2)
  have cover : ∀ e ∈ (Finset.univ : Finset ι), width e<3 → e∈S := by
    intro e _h narrow
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := positive e; omega⟩
  have cost := Erdos132.CircleGrid.deficit_budget Finset.univ S width 3 cover
  have deficit : (∑ i∈S, (3-width i)) ≤ S.card := by
    calc
      _ ≤ ∑ _i∈S, (1:ℕ) := Finset.sum_le_sum (fun i _ => by have := positive i; omega)
      _ = _ := by simp
  rw [Finset.card_univ] at cost
  change S.card ≤ 2 at few
  omega

#print axioms separated_secants
#print axioms outer_walk
#print axioms at_most_two_witnesses
#print axioms inner_walk

end

end Erdos132.CircleGapCount
