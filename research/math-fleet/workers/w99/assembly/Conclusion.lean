namespace W99
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem highChecked : SevenHighGlobal.sharpCheck [] 54 [23,137,547] 3
    (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 [] 54 [23,137,547] 3) = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fiveChecked : SevenFixedStrong.sharpCheck (anchor := 5) [] 38 [5,23,137,547] 3
    (Fixed.tree 5 (Fixed.boundary 5) 38 [5,23,137,547] 3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seventeenChecked : SevenFixedStrong.sharpCheck (anchor := 17) [] 42 [17,23,137,547] 3
    (Fixed.tree 17 (Fixed.boundary 17) 42 [17,23,137,547] 3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem anchor257Checked : SevenFixedStrong.sharpCheck (anchor := 257) [] 42 [11,43,257,23,137,547] 3
    (Fixed.tree 257 (Fixed.boundary 257) 42 [11,43,257,23,137,547] 3) = true := by decide +kernel
end W99

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  apply MathFleet.W43.bounded_of_initial_contradictions
  · intro P m C st
    exact SevenHighGlobal.sharpSound C [] (by intro X N hmem; simp at hmem) _ _ _ _ W99.highChecked st
  · intro P m C st
    exact SevenFixedStrong.sharpSound C [] (by intro X N hmem; simp at hmem) _ _ _ _ W99.fiveChecked st
  · intro P m C st
    exact SevenFixedStrong.sharpSound C [] (by intro X N hmem; simp at hmem) _ _ _ _ W99.seventeenChecked st
  · intro P m C st
    exact SevenFixedStrong.sharpSound C [] (by intro X N hmem; simp at hmem) _ _ _ _ W99.anchor257Checked st
