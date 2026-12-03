theorem OMA.solution : OMA.R_oeis_a242802_R1.H1 := by
  intro n hlo hhi
  obtain ⟨p, k, hp, hk, hn⟩ := A242802Certificate.cover n hlo hhi
  have hgood := A242802Certificate.good_of_mem hk
  have hkpos : 1 ≤ k := hgood.1
  refine ⟨p, hp, ?_, ?_⟩
  · omega
  · have hsub : n - p = k := by omega
    simpa only [hsub] using hgood
