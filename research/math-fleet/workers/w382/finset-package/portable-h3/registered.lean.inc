open OMA.Erdos142P23.FourTermInterval OMA.Erdos142P23.FourAP90 in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R2.H3 := by
  intro T inside free
  let s := selected T
  have legal : Free s 90 := selected_free free 90
  obtain ⟨left,right⟩ := half_counts inside
  change count s 0 45 = _ at left
  change count s 45 45 = _ at right
  change max (T.filter (fun i => i ≤ 45)).card (T.filter (fun i => ¬ i ≤ 45)).card = 23 →
    min (T.filter (fun i => i ≤ 45)).card (T.filter (fun i => ¬ i ≤ 45)).card ≤ 17
  rw [←left,←right]
  intro high
  rcases le_total (count s 0 45) (count s 45 45) with lr | rl
  · rw [max_eq_right lr] at high
    rw [min_eq_left lr]
    have swapL : count (backwards s) 0 45 = count s 45 45 := backwards_count s 0 45 (by decide)
    have swapR : count (backwards s) 45 45 = count s 0 45 := backwards_count s 45 45 (by decide)
    have opposite := OMA.Erdos142P23.FourTermInterval.PortableLeft.opposite23 (backwards_free legal) (swapL.trans high)
    rwa [swapR] at opposite
  · rw [max_eq_left rl] at high
    rw [min_eq_right rl]
    exact OMA.Erdos142P23.FourTermInterval.PortableLeft.opposite23 legal high
