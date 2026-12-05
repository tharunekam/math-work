import EightThreeDistances
import EightEndpointDeletions
import SaturatedEven

namespace Erdos132.DiameterSeparation
open Erdos132.PlanarGram Finset EuclideanGeometry
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

private theorem pad_positive (J : Finset ℝ) (positive : ∀ r ∈ J, 0<r)
    (n : ℕ) (le : J.card≤n) :
    ∃ T : Finset ℝ, J⊆T ∧ T.card=n ∧ ∀ r ∈ T, 0<r := by
  classical
  induction n with
  | zero => exact ⟨J,Subset.rfl,by omega,positive⟩
  | succ n ih =>
    by_cases full : J.card=n+1
    · exact ⟨J,Subset.rfl,full,positive⟩
    · obtain ⟨T,sub,cardT,posT⟩ := ih (by omega)
      let U := insert (0:ℝ) T
      have hU : U.Nonempty := insert_nonempty _ _
      let M := U.max' hU
      have nonneg : 0≤M := le_max' U _ (mem_insert_self _ _)
      have new : M+1∉T := by
        intro h
        have b : M+1≤M := le_max' U _ (mem_insert_of_mem h)
        linarith
      refine ⟨insert (M+1) T,fun _ h => mem_insert_of_mem (sub h),?_,?_⟩
      · rw [card_insert_of_notMem new,cardT]
      · intro r hr
        rcases mem_insert.mp hr with h|h
        · rw [h]
          linarith
        · exact posT _ h

set_option maxHeartbeats 1200000 in
/-- Every set of exactly eight points in the Euclidean plane determines at
least two distances counted as rare by the upstream definition. -/
theorem two_rare_of_card_eight (A : Finset Plane) (hn : A.card=8) :
    2≤(rareDistances A).card := by
  classical
  by_contra! fail
  let J := A.offDiag.image (fun p => dist p.1 p.2)
  have positive (r : ℝ) (hr : r∈J) : 0<r := by
    obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp hr
    exact dist_pos.mpr (mem_offDiag.mp h).2.2
  have realized (x : Plane) (hx : x∈A) (y : Plane) (hy : y∈A) (ne : x≠y) :
      dist x y∈J := mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,ne⟩,rfl⟩
  have lim := Erdos132.FrequencyBudget.distinct_lt_rare_add_half A (by omega)
  change J.card < (rareDistances A).card + A.card/2 at lim
  by_cases three : J.card≤3
  · obtain ⟨T,sub,c,posT⟩ := pad_positive J positive 3 three
    let e := T.orderIsoOfFin c
    let r (i : Fin 3) : ℝ := (e i).val
    have pos (i : Fin 3) : 0<r i := posT _ (e i).property
    have inc (i j : Fin 3) (h : i<j) : r i<r j := e.strictMono h
    apply eight_three_distances_impossible A hn (sq_pos_of_pos (pos 0))
      (pow_lt_pow_left₀ (inc 0 1 (by decide)) (pos 0).le (by decide : (2:ℕ)≠0))
      (pow_lt_pow_left₀ (inc 1 2 (by decide)) (pos 1).le (by decide : (2:ℕ)≠0))
    intro x hx y hy ne
    obtain ⟨i,hi⟩ := e.surjective ⟨dist x y,sub (realized x hx y hy ne)⟩
    have eq : sqDist x y=(r i)^2 :=
      congrArg (fun t : ℝ => t^2) (congrArg Subtype.val hi).symm
    fin_cases i <;> first | exact Or.inl eq | exact Or.inr (Or.inl eq) | exact Or.inr (Or.inr eq)
  · have four : J.card=4 := by omega
    let e := J.orderIsoOfFin four
    let r (i : Fin 4) : ℝ := (e i).val
    have pos (i : Fin 4) : 0<r i := positive _ (e i).property
    have inc (i j : Fin 4) (h : i<j) : r i<r j := e.strictMono h
    have len (x : Plane) (hx : x∈A) (y : Plane) (hy : y∈A) (ne : x≠y) :
        dist x y=r 0 ∨ dist x y=r 1 ∨ dist x y=r 2 ∨ dist x y=r 3 := by
      obtain ⟨i,hi⟩ := e.surjective ⟨dist x y,realized x hx y hy ne⟩
      have eq : dist x y=r i := (congrArg Subtype.val hi).symm
      fin_cases i <;> first | exact Or.inl eq | exact Or.inr (Or.inl eq)
                            | exact Or.inr (Or.inr (Or.inl eq)) | exact Or.inr (Or.inr (Or.inr eq))
    have upper (x : Plane) (hx : x∈A) (y : Plane) (hy : y∈A) : dist x y≤r 3 := by
      by_cases h : x=y
      · rw [h,dist_self]
        exact (pos 3).le
      · rcases len x hx y hy h with v|v|v|v <;> rw [v] <;> first
          | exact le_rfl | exact (inc _ _ (by decide)).le
    have hd : r 3∈rareDistances A :=
      mem_filter.mpr ⟨(e 3).property,Erdos132.CollinearRare.realized_pos (e 3).property,
        Nat.div_le_of_le_mul (Erdos132.DiameterArc.diameter_edges A _ (pos 3) upper)⟩
    obtain ⟨single,counts⟩ := Erdos132.FrequencyBudget.even_saturated_counts A 4 (by decide)
      (by omega) four (r 3) hd (by omega)
    have short := counts (r 0) (e 0).property (inc 0 3 (by decide)).ne
    rw [hn] at short
    apply eight_saturated_impossible A hn (pos 0) (inc 0 1 (by decide))
      (inc 1 2 (by decide)) (inc 2 3 (by decide)) len short single
    obtain ⟨⟨x,y⟩,hpair,eq⟩ := mem_image.mp (show r 3∈J from (e 3).property)
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp hpair
    exact ⟨x,hx,y,hy,ne,eq⟩

end Erdos132.DiameterSeparation
#print axioms Erdos132.DiameterSeparation.two_rare_of_card_eight
