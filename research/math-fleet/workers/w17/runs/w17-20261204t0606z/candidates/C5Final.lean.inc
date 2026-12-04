namespace MathFleetC5Incidence

noncomputable section
open scoped BigOperators

theorem near_cycle_sparse_mask {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (c : C → W)
    (hTF : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj x z)
    (hcycle : ∀ i j : C, G.Adj (c i) (c j) ↔ cycAdj i j)
    (w : W → ℝ) (hw : ∀ v, 0 ≤ w v) (hsum : (∑ v, w v) = 1)
    (hind : ∀ T : Finset W, (∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y) →
      (∑ v ∈ T, w v) ≤ 2 / 5)
    (hregion : 13 * (∑ v ∈ bad G.Adj c, w v) +
      6 * (∑ v ∈ extraTwins G.Adj c, w v) ≤ 2 / 5) :
    ∃ (I : Finset W) (j : W), j ∉ I ∧
      (∑ v ∈ I, w v) ≤ 1 / 2 ∧ 1 / 2 - (∑ v ∈ I, w v) ≤ w j ∧
      let f := fun v => if v ∈ I then w v else if v = j then
        1 / 2 - (∑ u ∈ I, w u) else 0
      25 * (∑ x : W, ∑ u : W, if G.Adj x u then f x * f u else 0) ≤ 1 := by
  let y : C → ℝ := fun i => ∑ v ∈ twin G.Adj c i, w v
  let e : ℝ := ∑ v ∈ bad G.Adj c, w v
  let tau : ℝ := ∑ v ∈ extraTwins G.Adj c, w v
  let F : K → Finset W := fullClass G.Adj c
  let B : K → Finset W := badChosen G.Adj c
  let Mask : K → Finset W := fun k => F k ∪ B k
  let p : K → W := fun k => c (pivot k)
  let z : C → Bool → ℝ := fun i b => ∑ v ∈ B (i,b), w v
  let zp : C → Bool → ℝ := fun i b => ∑ v ∈ badChosenPivot G.Adj c (i,b), w v
  let r : C → Bool → ℝ := fun i b => 1 / 2 - MathFleetC5Clip.pairMass y i - z i b
  let f : C → Bool → W → ℝ := fun i b v =>
    if v ∈ Mask (i,b) then w v else if v = p (i,b) then r i b else 0
  let cost : C → Bool → ℝ := fun i b =>
    ∑ x : W, ∑ v : W, if G.Adj x v then f i b x * f i b v else 0
  have hsym : ∀ x y, G.Adj x y → G.Adj y x := fun _ _ h => G.symm h
  have he : 0 ≤ e := Finset.sum_nonneg (fun v _ => hw v)
  have ht : 0 ≤ tau := Finset.sum_nonneg (fun v _ => hw v)
  have hy : (∑ i, y i) = 1 - e := class_partition_mass G.Adj c w hsum
  have hpair : ∀ i : C, y i + y (i + 2) ≤ 2 / 5 := by
    intro i
    have h := hind (F (i,false)) (fullClass_independent G.Adj c hsym hTF (i,false))
    change (∑ v ∈ fullClass G.Adj c (i,false), w v) ≤ 2 / 5 at h
    rw [full_mass] at h
    exact h
  have hdis (k : K) : Disjoint (F k) (B k) := full_chosen_disjoint G.Adj c k
  have hm (i : C) (b : Bool) :
      (∑ v ∈ Mask (i,b), w v) = MathFleetC5Clip.pairMass y i + z i b := by
    change (∑ v ∈ F (i,b) ∪ B (i,b), w v) = _
    rw [Finset.sum_union (hdis (i,b))]
    change (∑ v ∈ fullClass G.Adj c (i,b), w v) + z i b = _
    rw [full_mass] <;> rfl
  have hz0 (i : C) (b : Bool) : 0 ≤ z i b := Finset.sum_nonneg (fun v _ => hw v)
  have hzle (i : C) (b : Bool) : z i b ≤ e := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun v _ _ => hw v)
  have hzp0 (i : C) (b : Bool) : 0 ≤ zp i b := Finset.sum_nonneg (fun v _ => hw v)
  have hfeas (i : C) (b : Bool) : 0 ≤ r i b ∧ r i b ≤ w (p (i,b)) :=
    MathFleetC5Clip.ten_witness_feasible_sharp y e tau hy hpair he ht hregion i
      (pivot (i,b)) (z i b) (w (p (i,b))) (hz0 i b) (hzle i b)
      (pivot_literal_mass G.Adj c hcycle w hw (pivot (i,b)))
  have hmeanZ : 3 * e / 5 ≤ MathFleetC5Clip.mean10 z :=
    bad_chosen_mass_mean G.Adj c hsym hTF hcycle w hw
  have hmeanP : MathFleetC5Clip.mean10 zp ≤ e / 5 :=
    bad_chosen_pivot_mass_mean G.Adj c hsym hTF hcycle w hw
  have hcost (i : C) (b : Bool) : cost i b ≤
      2 * (1 / 2 - MathFleetC5Clip.pairMass y i) * MathFleetC5Clip.endpointMass y i b -
        2 * z i b * MathFleetC5Clip.endpointMass y i b + 2 * tau * z i b +
        2 * (1 / 10 + 2 * e) * zp i b + (z i b) ^ 2 := by
    have hyend : y (endpoint (i,b)) = MathFleetC5Clip.endpointMass y i b := by
      cases b <;> rfl
    have hE := MathFleetC5Energy.restricted_energy_bound G w (F (i,b)) (B (i,b))
      (p (i,b)) (r i b) (y (endpoint (i,b))) tau (z i b) (zp i b)
      hw (hfeas i b).1 (fun _ hx => Finset.disjoint_left.mp (hdis (i,b)) hx)
      (pivot_not_fullClass G.Adj c hcycle (i,b)) (pivot_not_badChosen G.Adj c hcycle (i,b))
      (fullClass_independent G.Adj c hsym hTF (i,b)) rfl
      (fun _ hb => bad_to_full_mass_le G.Adj c hcycle w hw hb)
      (pivot_to_full_mass_le G.Adj c hsym w hw (i,b))
      (le_of_eq (pivot_to_bad_mass_eq G.Adj c hsym w (i,b)))
    change cost i b ≤ 2 * r i b * y (endpoint (i,b)) +
      2 * tau * z i b + 2 * r i b * zp i b + (z i b)^2 at hE
    rw [hyend] at hE
    have hrmax : r i b ≤ 1 / 10 + 2 * e := by
      have h1 := (abs_le.mp (MathFleetC5Clip.class_mass_clip y e hy hpair i)).1
      have h2 := (abs_le.mp (MathFleetC5Clip.class_mass_clip y e hy hpair (i+2))).1
      dsimp only [r, MathFleetC5Clip.pairMass]
      linarith only [h1, h2, hz0 i b]
    have hbnd := mul_le_mul_of_nonneg_right hrmax (hzp0 i b)
    dsimp only [r] at hE hbnd
    nlinarith only [hE, hbnd]
  obtain ⟨i,b,hcost'⟩ := MathFleetC5Clip.ten_witness_sparse_sharp y e tau hy hpair he ht
    hregion z zp cost hz0 hzle hmeanZ hmeanP hcost
  have hnot : p (i,b) ∉ Mask (i,b) := by
    exact fun hx => (Finset.mem_union.mp hx).elim
      (pivot_not_fullClass G.Adj c hcycle (i,b)) (pivot_not_badChosen G.Adj c hcycle (i,b))
  have hrid : 1 / 2 - (∑ v ∈ Mask (i,b), w v) = r i b := by
    rw [hm]
    dsimp only [r]
    ring
  refine ⟨Mask (i,b), p (i,b), hnot, ?_, ?_, ?_⟩
  · have hn := (hfeas i b).1
    linarith only [hrid, hn]
  · rw [hrid]
    exact (hfeas i b).2
  · dsimp only
    rw [hrid]
    change 25 * cost i b ≤ 1
    linarith only [hcost']

end
end MathFleetC5Incidence
