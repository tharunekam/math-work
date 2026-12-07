import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H1.R1.H1: hypothesis H1 of reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H1.R1
-- Credit: @tharunekam
-- H1 := let C := Fin 16 → Fin 16 → Fin 16 → Bool   let packet (h : C) : Prop := ∀ a b c d, a < b → b < c → c < d →     (h a b c = h a b d ∧ h a b d = h a c d) ∨     (h a b c = h a b d ∧ h a c d = h b c d) ∨     (h a b d = h a c d ∧ h a c d = h b c d)   let cupCap6 (h : C) : Prop :=     (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧       h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨     (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧       h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨     (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧       h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨     (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧       h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)   ∀ h : C, packet h → h 6 7 8 = false → h 7 8 9 = false →   h 5 6 7 = true → h 8 9 10 = true →   ¬ (h 12 13 14 = true ∧ h 10 11 12 = true) →   ¬ (h 12 13 14 = true) →   h 6 9 11 = true →   ¬ (h 1 2 3 = true ∧ h 11 13 14 = true) →   ¬ (h 1 2 3 = true) →   ¬ (h 7 8 11 = true) →   h 5 6 9 = true ∧ h 11 13 14 = true →   h 7 9 12 = true →   cupCap6 h

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
  sorry

