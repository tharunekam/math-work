import W390BoundaryRows

/-! Each disallowed boundary profile yields a contradiction using only quartets
with at least two light vertices. The finite branches below invoke the four-face
law directly on the specified vertices. -/

namespace W390WeightedBoundary

open W390AnchoredWitness

private theorem reject {e : Signal} (law : W390LinkVC.CleanLaw e) (a b c d : Vertex)
    {w x y z : ℕ} (hw : (e a b c : ℕ) = w) (hx : (e a b d : ℕ) = x)
    (hy : (e a c d : ℕ) = y) (hz : (e b c d : ℕ) = z)
    (bad : w+x+y+z = 1 ∨ w+x+y+z = 4) : False := by
  have legal := law a b c d
  rw [hw, hx, hy, hz] at legal
  exact bad.elim legal.1 legal.2

private theorem zero_of_not_one {b : Fin 2} (h : (b : ℕ) = 1 → False) : (b : ℕ) = 0 := by
  fin_cases b
  · rfl
  · exact (h rfl).elim

private theorem one_of_not_zero {b : Fin 2} (h : (b : ℕ) = 0 → False) : (b : ℕ) = 1 := by
  fin_cases b
  · exact (h rfl).elim
  · rfl

private theorem split_face (b : Fin 2) (z : (b : ℕ) = 0 → False)
    (o : (b : ℕ) = 1 → False) : False := o (one_of_not_zero z)

private theorem extract_bit (e : Signal) (a : Fin 4) (j : Fin 10) {m : Fin 1024}
    (hm : rowMask e a = m) :
    (e (light a) (pairAt j).1 (pairAt j).2 : ℕ) = bit m.val j.val := by
  simpa only [hm] using (row_bit e a j).symm

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem excluded_0 (H : Graph) (law : W390LinkVC.CleanLaw (W390FaceLaw.bit H))
    (_fixed : HeavyFixed H)
    (r0 : rowMask (W390FaceLaw.bit H) 0 = 420)
    (r1 : rowMask (W390FaceLaw.bit H) 1 = 658)
    (r2 : rowMask (W390FaceLaw.bit H) 2 = 914)
    (r3 : rowMask (W390FaceLaw.bit H) 3 = 121) : False := by
  let e : Signal := W390FaceLaw.bit H
  have h045 : (e 0 4 5 : ℕ) = 0 := extract_bit e 0 0 r0
  have h046 : (e 0 4 6 : ℕ) = 0 := extract_bit e 0 1 r0
  have h047 : (e 0 4 7 : ℕ) = 1 := extract_bit e 0 2 r0
  have h048 : (e 0 4 8 : ℕ) = 0 := extract_bit e 0 3 r0
  have h057 : (e 0 5 7 : ℕ) = 1 := extract_bit e 0 5 r0
  have h058 : (e 0 5 8 : ℕ) = 0 := extract_bit e 0 6 r0
  have h067 : (e 0 6 7 : ℕ) = 1 := extract_bit e 0 7 r0
  have h068 : (e 0 6 8 : ℕ) = 1 := extract_bit e 0 8 r0
  have h078 : (e 0 7 8 : ℕ) = 0 := extract_bit e 0 9 r0
  have h145 : (e 1 4 5 : ℕ) = 0 := extract_bit e 1 0 r1
  have h146 : (e 1 4 6 : ℕ) = 1 := extract_bit e 1 1 r1
  have h147 : (e 1 4 7 : ℕ) = 0 := extract_bit e 1 2 r1
  have h148 : (e 1 4 8 : ℕ) = 0 := extract_bit e 1 3 r1
  have h156 : (e 1 5 6 : ℕ) = 1 := extract_bit e 1 4 r1
  have h157 : (e 1 5 7 : ℕ) = 0 := extract_bit e 1 5 r1
  have h167 : (e 1 6 7 : ℕ) = 1 := extract_bit e 1 7 r1
  have h168 : (e 1 6 8 : ℕ) = 0 := extract_bit e 1 8 r1
  have h178 : (e 1 7 8 : ℕ) = 1 := extract_bit e 1 9 r1
  have h245 : (e 2 4 5 : ℕ) = 0 := extract_bit e 2 0 r2
  have h246 : (e 2 4 6 : ℕ) = 1 := extract_bit e 2 1 r2
  have h247 : (e 2 4 7 : ℕ) = 0 := extract_bit e 2 2 r2
  have h248 : (e 2 4 8 : ℕ) = 0 := extract_bit e 2 3 r2
  have h256 : (e 2 5 6 : ℕ) = 1 := extract_bit e 2 4 r2
  have h267 : (e 2 6 7 : ℕ) = 1 := extract_bit e 2 7 r2
  have h268 : (e 2 6 8 : ℕ) = 1 := extract_bit e 2 8 r2
  have h278 : (e 2 7 8 : ℕ) = 1 := extract_bit e 2 9 r2
  have h345 : (e 3 4 5 : ℕ) = 1 := extract_bit e 3 0 r3
  have h346 : (e 3 4 6 : ℕ) = 0 := extract_bit e 3 1 r3
  have h347 : (e 3 4 7 : ℕ) = 0 := extract_bit e 3 2 r3
  have h348 : (e 3 4 8 : ℕ) = 1 := extract_bit e 3 3 r3
  have h356 : (e 3 5 6 : ℕ) = 1 := extract_bit e 3 4 r3
  have h357 : (e 3 5 7 : ℕ) = 1 := extract_bit e 3 5 r3
  have h358 : (e 3 5 8 : ℕ) = 1 := extract_bit e 3 6 r3
  have h367 : (e 3 6 7 : ℕ) = 0 := extract_bit e 3 7 r3
  have h368 : (e 3 6 8 : ℕ) = 0 := extract_bit e 3 8 r3
  have h378 : (e 3 7 8 : ℕ) = 0 := extract_bit e 3 9 r3
  apply split_face (e 0 1 4)
  · intro h014
    have h016 : (e 0 1 6 : ℕ) = 1 := one_of_not_zero (fun h016 => reject law 0 1 4 6 h014 h016 h046 h146 (Or.inl rfl))
    have h017 : (e 0 1 7 : ℕ) = 1 := one_of_not_zero (fun h017 => reject law 0 1 4 7 h014 h017 h047 h147 (Or.inl rfl))
    exact reject law 0 1 6 7 h016 h017 h067 h167 (Or.inr rfl)
  · intro h014
    have h015 : (e 0 1 5 : ℕ) = 1 := one_of_not_zero (fun h015 => reject law 0 1 4 5 h014 h015 h045 h145 (Or.inl rfl))
    have h018 : (e 0 1 8 : ℕ) = 1 := one_of_not_zero (fun h018 => reject law 0 1 4 8 h014 h018 h048 h148 (Or.inl rfl))
    apply split_face (e 0 1 6)
    · intro h016
      apply split_face (e 0 1 7)
      · intro h017
        apply split_face (e 0 3 4)
        · intro h034
          have h035 : (e 0 3 5 : ℕ) = 1 := one_of_not_zero (fun h035 => reject law 0 3 4 5 h034 h035 h045 h345 (Or.inl rfl))
          have h037 : (e 0 3 7 : ℕ) = 1 := one_of_not_zero (fun h037 => reject law 0 3 4 7 h034 h037 h047 h347 (Or.inl rfl))
          exact reject law 0 3 5 7 h035 h037 h057 h357 (Or.inr rfl)
        · intro h034
          have h036 : (e 0 3 6 : ℕ) = 1 := one_of_not_zero (fun h036 => reject law 0 3 4 6 h034 h036 h046 h346 (Or.inl rfl))
          apply split_face (e 0 3 5)
          · intro h035
            have h038 : (e 0 3 8 : ℕ) = 1 := one_of_not_zero (fun h038 => reject law 0 3 5 8 h035 h038 h058 h358 (Or.inl rfl))
            apply split_face (e 0 1 3)
            · intro h013
              have h135 : (e 1 3 5 : ℕ) = 1 := one_of_not_zero (fun h135 => reject law 0 1 3 5 h013 h015 h035 h135 (Or.inl rfl))
              have h136 : (e 1 3 6 : ℕ) = 1 := one_of_not_zero (fun h136 => reject law 0 1 3 6 h013 h016 h036 h136 (Or.inl rfl))
              exact reject law 1 3 5 6 h135 h136 h156 h356 (Or.inr rfl)
            · intro h013
              have h134 : (e 1 3 4 : ℕ) = 0 := zero_of_not_one (fun h134 => reject law 0 1 3 4 h013 h014 h034 h134 (Or.inr rfl))
              have h138 : (e 1 3 8 : ℕ) = 0 := zero_of_not_one (fun h138 => reject law 0 1 3 8 h013 h018 h038 h138 (Or.inr rfl))
              exact reject law 1 3 4 8 h134 h138 h148 h348 (Or.inl rfl)
          · intro h035
            have h037 : (e 0 3 7 : ℕ) = 0 := zero_of_not_one (fun h037 => reject law 0 3 5 7 h035 h037 h057 h357 (Or.inr rfl))
            apply split_face (e 0 1 3)
            · intro h013
              have h136 : (e 1 3 6 : ℕ) = 1 := one_of_not_zero (fun h136 => reject law 0 1 3 6 h013 h016 h036 h136 (Or.inl rfl))
              have h137 : (e 1 3 7 : ℕ) = 0 := zero_of_not_one (fun h137 => reject law 0 1 3 7 h013 h017 h037 h137 (Or.inl rfl))
              have h135 : (e 1 3 5 : ℕ) = 0 := zero_of_not_one (fun h135 => reject law 1 3 5 6 h135 h136 h156 h356 (Or.inr rfl))
              exact reject law 1 3 5 7 h135 h137 h157 h357 (Or.inl rfl)
            · intro h013
              have h134 : (e 1 3 4 : ℕ) = 0 := zero_of_not_one (fun h134 => reject law 0 1 3 4 h013 h014 h034 h134 (Or.inr rfl))
              have h135 : (e 1 3 5 : ℕ) = 0 := zero_of_not_one (fun h135 => reject law 0 1 3 5 h013 h015 h035 h135 (Or.inr rfl))
              exact reject law 1 3 4 5 h134 h135 h145 h345 (Or.inl rfl)
      · intro h017
        apply split_face (e 0 2 4)
        · intro h024
          have h026 : (e 0 2 6 : ℕ) = 1 := one_of_not_zero (fun h026 => reject law 0 2 4 6 h024 h026 h046 h246 (Or.inl rfl))
          have h027 : (e 0 2 7 : ℕ) = 1 := one_of_not_zero (fun h027 => reject law 0 2 4 7 h024 h027 h047 h247 (Or.inl rfl))
          exact reject law 0 2 6 7 h026 h027 h067 h267 (Or.inr rfl)
        · intro h024
          have h025 : (e 0 2 5 : ℕ) = 1 := one_of_not_zero (fun h025 => reject law 0 2 4 5 h024 h025 h045 h245 (Or.inl rfl))
          have h028 : (e 0 2 8 : ℕ) = 1 := one_of_not_zero (fun h028 => reject law 0 2 4 8 h024 h028 h048 h248 (Or.inl rfl))
          have h026 : (e 0 2 6 : ℕ) = 0 := zero_of_not_one (fun h026 => reject law 0 2 6 8 h026 h028 h068 h268 (Or.inr rfl))
          apply split_face (e 0 1 2)
          · intro h012
            have h126 : (e 1 2 6 : ℕ) = 0 := zero_of_not_one (fun h126 => reject law 0 1 2 6 h012 h016 h026 h126 (Or.inl rfl))
            have h128 : (e 1 2 8 : ℕ) = 1 := one_of_not_zero (fun h128 => reject law 1 2 6 8 h126 h128 h168 h268 (Or.inl rfl))
            have h127 : (e 1 2 7 : ℕ) = 0 := zero_of_not_one (fun h127 => reject law 1 2 7 8 h127 h128 h178 h278 (Or.inr rfl))
            have h124 : (e 1 2 4 : ℕ) = 0 := zero_of_not_one (fun h124 => reject law 1 2 4 7 h124 h127 h147 h247 (Or.inl rfl))
            exact reject law 1 2 4 8 h124 h128 h148 h248 (Or.inl rfl)
          · intro h012
            have h124 : (e 1 2 4 : ℕ) = 0 := zero_of_not_one (fun h124 => reject law 0 1 2 4 h012 h014 h024 h124 (Or.inr rfl))
            have h125 : (e 1 2 5 : ℕ) = 0 := zero_of_not_one (fun h125 => reject law 0 1 2 5 h012 h015 h025 h125 (Or.inr rfl))
            have h126 : (e 1 2 6 : ℕ) = 1 := one_of_not_zero (fun h126 => reject law 0 1 2 6 h012 h016 h026 h126 (Or.inl rfl))
            apply split_face (e 0 3 4)
            · intro h034
              have h035 : (e 0 3 5 : ℕ) = 1 := one_of_not_zero (fun h035 => reject law 0 3 4 5 h034 h035 h045 h345 (Or.inl rfl))
              have h037 : (e 0 3 7 : ℕ) = 1 := one_of_not_zero (fun h037 => reject law 0 3 4 7 h034 h037 h047 h347 (Or.inl rfl))
              exact reject law 0 3 5 7 h035 h037 h057 h357 (Or.inr rfl)
            · intro h034
              have h036 : (e 0 3 6 : ℕ) = 1 := one_of_not_zero (fun h036 => reject law 0 3 4 6 h034 h036 h046 h346 (Or.inl rfl))
              apply split_face (e 0 3 5)
              · intro h035
                have h038 : (e 0 3 8 : ℕ) = 1 := one_of_not_zero (fun h038 => reject law 0 3 5 8 h035 h038 h058 h358 (Or.inl rfl))
                apply split_face (e 0 1 3)
                · intro h013
                  have h135 : (e 1 3 5 : ℕ) = 1 := one_of_not_zero (fun h135 => reject law 0 1 3 5 h013 h015 h035 h135 (Or.inl rfl))
                  have h136 : (e 1 3 6 : ℕ) = 1 := one_of_not_zero (fun h136 => reject law 0 1 3 6 h013 h016 h036 h136 (Or.inl rfl))
                  exact reject law 1 3 5 6 h135 h136 h156 h356 (Or.inr rfl)
                · intro h013
                  have h134 : (e 1 3 4 : ℕ) = 0 := zero_of_not_one (fun h134 => reject law 0 1 3 4 h013 h014 h034 h134 (Or.inr rfl))
                  have h138 : (e 1 3 8 : ℕ) = 0 := zero_of_not_one (fun h138 => reject law 0 1 3 8 h013 h018 h038 h138 (Or.inr rfl))
                  exact reject law 1 3 4 8 h134 h138 h148 h348 (Or.inl rfl)
              · intro h035
                have h037 : (e 0 3 7 : ℕ) = 0 := zero_of_not_one (fun h037 => reject law 0 3 5 7 h035 h037 h057 h357 (Or.inr rfl))
                apply split_face (e 0 1 3)
                · intro h013
                  have h136 : (e 1 3 6 : ℕ) = 1 := one_of_not_zero (fun h136 => reject law 0 1 3 6 h013 h016 h036 h136 (Or.inl rfl))
                  have h137 : (e 1 3 7 : ℕ) = 1 := one_of_not_zero (fun h137 => reject law 0 1 3 7 h013 h017 h037 h137 (Or.inl rfl))
                  have h134 : (e 1 3 4 : ℕ) = 1 := one_of_not_zero (fun h134 => reject law 1 3 4 7 h134 h137 h147 h347 (Or.inl rfl))
                  have h135 : (e 1 3 5 : ℕ) = 0 := zero_of_not_one (fun h135 => reject law 1 3 5 6 h135 h136 h156 h356 (Or.inr rfl))
                  apply split_face (e 0 2 3)
                  · intro h023
                    have h123 : (e 1 2 3 : ℕ) = 1 := one_of_not_zero (fun h123 => reject law 0 1 2 3 h012 h013 h023 h123 (Or.inl rfl))
                    have h236 : (e 2 3 6 : ℕ) = 1 := one_of_not_zero (fun h236 => reject law 0 2 3 6 h023 h026 h036 h236 (Or.inl rfl))
                    exact reject law 1 2 3 6 h123 h126 h136 h236 (Or.inr rfl)
                  · intro h023
                    have h234 : (e 2 3 4 : ℕ) = 0 := zero_of_not_one (fun h234 => reject law 0 2 3 4 h023 h024 h034 h234 (Or.inr rfl))
                    have h235 : (e 2 3 5 : ℕ) = 0 := zero_of_not_one (fun h235 => reject law 0 2 3 5 h023 h025 h035 h235 (Or.inr rfl))
                    have h123 : (e 1 2 3 : ℕ) = 1 := one_of_not_zero (fun h123 => reject law 1 2 3 4 h123 h124 h134 h234 (Or.inl rfl))
                    exact reject law 1 2 3 5 h123 h125 h135 h235 (Or.inl rfl)
                · intro h013
                  have h134 : (e 1 3 4 : ℕ) = 0 := zero_of_not_one (fun h134 => reject law 0 1 3 4 h013 h014 h034 h134 (Or.inr rfl))
                  have h135 : (e 1 3 5 : ℕ) = 0 := zero_of_not_one (fun h135 => reject law 0 1 3 5 h013 h015 h035 h135 (Or.inr rfl))
                  exact reject law 1 3 4 5 h134 h135 h145 h345 (Or.inl rfl)
    · intro h016
      have h017 : (e 0 1 7 : ℕ) = 0 := zero_of_not_one (fun h017 => reject law 0 1 6 7 h016 h017 h067 h167 (Or.inr rfl))
      apply split_face (e 0 2 4)
      · intro h024
        have h026 : (e 0 2 6 : ℕ) = 1 := one_of_not_zero (fun h026 => reject law 0 2 4 6 h024 h026 h046 h246 (Or.inl rfl))
        have h027 : (e 0 2 7 : ℕ) = 1 := one_of_not_zero (fun h027 => reject law 0 2 4 7 h024 h027 h047 h247 (Or.inl rfl))
        exact reject law 0 2 6 7 h026 h027 h067 h267 (Or.inr rfl)
      · intro h024
        have h025 : (e 0 2 5 : ℕ) = 1 := one_of_not_zero (fun h025 => reject law 0 2 4 5 h024 h025 h045 h245 (Or.inl rfl))
        have h028 : (e 0 2 8 : ℕ) = 1 := one_of_not_zero (fun h028 => reject law 0 2 4 8 h024 h028 h048 h248 (Or.inl rfl))
        have h026 : (e 0 2 6 : ℕ) = 0 := zero_of_not_one (fun h026 => reject law 0 2 6 8 h026 h028 h068 h268 (Or.inr rfl))
        apply split_face (e 0 2 7)
        · intro h027
          apply split_face (e 0 1 2)
          · intro h012
            have h126 : (e 1 2 6 : ℕ) = 1 := one_of_not_zero (fun h126 => reject law 0 1 2 6 h012 h016 h026 h126 (Or.inl rfl))
            have h124 : (e 1 2 4 : ℕ) = 0 := zero_of_not_one (fun h124 => reject law 1 2 4 6 h124 h126 h146 h246 (Or.inr rfl))
            have h128 : (e 1 2 8 : ℕ) = 0 := zero_of_not_one (fun h128 => reject law 1 2 4 8 h124 h128 h148 h248 (Or.inl rfl))
            apply split_face (e 0 3 4)
            · intro h034
              have h035 : (e 0 3 5 : ℕ) = 1 := one_of_not_zero (fun h035 => reject law 0 3 4 5 h034 h035 h045 h345 (Or.inl rfl))
              have h037 : (e 0 3 7 : ℕ) = 1 := one_of_not_zero (fun h037 => reject law 0 3 4 7 h034 h037 h047 h347 (Or.inl rfl))
              exact reject law 0 3 5 7 h035 h037 h057 h357 (Or.inr rfl)
            · intro h034
              have h036 : (e 0 3 6 : ℕ) = 1 := one_of_not_zero (fun h036 => reject law 0 3 4 6 h034 h036 h046 h346 (Or.inl rfl))
              apply split_face (e 0 3 5)
              · intro h035
                have h038 : (e 0 3 8 : ℕ) = 1 := one_of_not_zero (fun h038 => reject law 0 3 5 8 h035 h038 h058 h358 (Or.inl rfl))
                apply split_face (e 0 1 3)
                · intro h013
                  have h135 : (e 1 3 5 : ℕ) = 1 := one_of_not_zero (fun h135 => reject law 0 1 3 5 h013 h015 h035 h135 (Or.inl rfl))
                  have h136 : (e 1 3 6 : ℕ) = 0 := zero_of_not_one (fun h136 => reject law 1 3 5 6 h135 h136 h156 h356 (Or.inr rfl))
                  have h138 : (e 1 3 8 : ℕ) = 0 := zero_of_not_one (fun h138 => reject law 1 3 6 8 h136 h138 h168 h368 (Or.inl rfl))
                  apply split_face (e 0 2 3)
                  · intro h023
                    have h235 : (e 2 3 5 : ℕ) = 1 := one_of_not_zero (fun h235 => reject law 0 2 3 5 h023 h025 h035 h235 (Or.inl rfl))
                    have h236 : (e 2 3 6 : ℕ) = 1 := one_of_not_zero (fun h236 => reject law 0 2 3 6 h023 h026 h036 h236 (Or.inl rfl))
                    exact reject law 2 3 5 6 h235 h236 h256 h356 (Or.inr rfl)
                  · intro h023
                    have h123 : (e 1 2 3 : ℕ) = 1 := one_of_not_zero (fun h123 => reject law 0 1 2 3 h012 h013 h023 h123 (Or.inl rfl))
                    have h238 : (e 2 3 8 : ℕ) = 0 := zero_of_not_one (fun h238 => reject law 0 2 3 8 h023 h028 h038 h238 (Or.inr rfl))
                    exact reject law 1 2 3 8 h123 h128 h138 h238 (Or.inl rfl)
                · intro h013
                  have h134 : (e 1 3 4 : ℕ) = 0 := zero_of_not_one (fun h134 => reject law 0 1 3 4 h013 h014 h034 h134 (Or.inr rfl))
                  have h136 : (e 1 3 6 : ℕ) = 0 := zero_of_not_one (fun h136 => reject law 0 1 3 6 h013 h016 h036 h136 (Or.inr rfl))
                  exact reject law 1 3 4 6 h134 h136 h146 h346 (Or.inl rfl)
              · intro h035
                have h037 : (e 0 3 7 : ℕ) = 0 := zero_of_not_one (fun h037 => reject law 0 3 5 7 h035 h037 h057 h357 (Or.inr rfl))
                apply split_face (e 0 1 3)
                · intro h013
                  have h137 : (e 1 3 7 : ℕ) = 0 := zero_of_not_one (fun h137 => reject law 0 1 3 7 h013 h017 h037 h137 (Or.inl rfl))
                  have h135 : (e 1 3 5 : ℕ) = 1 := one_of_not_zero (fun h135 => reject law 1 3 5 7 h135 h137 h157 h357 (Or.inl rfl))
                  have h136 : (e 1 3 6 : ℕ) = 1 := one_of_not_zero (fun h136 => reject law 1 3 6 7 h136 h137 h167 h367 (Or.inl rfl))
                  exact reject law 1 3 5 6 h135 h136 h156 h356 (Or.inr rfl)
                · intro h013
                  have h134 : (e 1 3 4 : ℕ) = 0 := zero_of_not_one (fun h134 => reject law 0 1 3 4 h013 h014 h034 h134 (Or.inr rfl))
                  have h135 : (e 1 3 5 : ℕ) = 0 := zero_of_not_one (fun h135 => reject law 0 1 3 5 h013 h015 h035 h135 (Or.inr rfl))
                  exact reject law 1 3 4 5 h134 h135 h145 h345 (Or.inl rfl)
          · intro h012
            have h124 : (e 1 2 4 : ℕ) = 0 := zero_of_not_one (fun h124 => reject law 0 1 2 4 h012 h014 h024 h124 (Or.inr rfl))
            have h127 : (e 1 2 7 : ℕ) = 1 := one_of_not_zero (fun h127 => reject law 0 1 2 7 h012 h017 h027 h127 (Or.inl rfl))
            exact reject law 1 2 4 7 h124 h127 h147 h247 (Or.inl rfl)
        · intro h027
          apply split_face (e 0 1 2)
          · intro h012
            have h126 : (e 1 2 6 : ℕ) = 1 := one_of_not_zero (fun h126 => reject law 0 1 2 6 h012 h016 h026 h126 (Or.inl rfl))
            have h127 : (e 1 2 7 : ℕ) = 1 := one_of_not_zero (fun h127 => reject law 0 1 2 7 h012 h017 h027 h127 (Or.inl rfl))
            have h124 : (e 1 2 4 : ℕ) = 0 := zero_of_not_one (fun h124 => reject law 1 2 4 6 h124 h126 h146 h246 (Or.inr rfl))
            exact reject law 1 2 4 7 h124 h127 h147 h247 (Or.inl rfl)
          · intro h012
            have h124 : (e 1 2 4 : ℕ) = 0 := zero_of_not_one (fun h124 => reject law 0 1 2 4 h012 h014 h024 h124 (Or.inr rfl))
            have h128 : (e 1 2 8 : ℕ) = 0 := zero_of_not_one (fun h128 => reject law 0 1 2 8 h012 h018 h028 h128 (Or.inr rfl))
            apply split_face (e 0 3 4)
            · intro h034
              have h035 : (e 0 3 5 : ℕ) = 1 := one_of_not_zero (fun h035 => reject law 0 3 4 5 h034 h035 h045 h345 (Or.inl rfl))
              have h037 : (e 0 3 7 : ℕ) = 1 := one_of_not_zero (fun h037 => reject law 0 3 4 7 h034 h037 h047 h347 (Or.inl rfl))
              exact reject law 0 3 5 7 h035 h037 h057 h357 (Or.inr rfl)
            · intro h034
              have h036 : (e 0 3 6 : ℕ) = 1 := one_of_not_zero (fun h036 => reject law 0 3 4 6 h034 h036 h046 h346 (Or.inl rfl))
              apply split_face (e 0 3 5)
              · intro h035
                have h038 : (e 0 3 8 : ℕ) = 1 := one_of_not_zero (fun h038 => reject law 0 3 5 8 h035 h038 h058 h358 (Or.inl rfl))
                have h037 : (e 0 3 7 : ℕ) = 1 := one_of_not_zero (fun h037 => reject law 0 3 7 8 h037 h038 h078 h378 (Or.inl rfl))
                apply split_face (e 0 1 3)
                · intro h013
                  have h135 : (e 1 3 5 : ℕ) = 1 := one_of_not_zero (fun h135 => reject law 0 1 3 5 h013 h015 h035 h135 (Or.inl rfl))
                  have h137 : (e 1 3 7 : ℕ) = 1 := one_of_not_zero (fun h137 => reject law 0 1 3 7 h013 h017 h037 h137 (Or.inl rfl))
                  have h134 : (e 1 3 4 : ℕ) = 1 := one_of_not_zero (fun h134 => reject law 1 3 4 7 h134 h137 h147 h347 (Or.inl rfl))
                  have h136 : (e 1 3 6 : ℕ) = 0 := zero_of_not_one (fun h136 => reject law 1 3 5 6 h135 h136 h156 h356 (Or.inr rfl))
                  have h138 : (e 1 3 8 : ℕ) = 0 := zero_of_not_one (fun h138 => reject law 1 3 6 8 h136 h138 h168 h368 (Or.inl rfl))
                  apply split_face (e 0 2 3)
                  · intro h023
                    have h235 : (e 2 3 5 : ℕ) = 1 := one_of_not_zero (fun h235 => reject law 0 2 3 5 h023 h025 h035 h235 (Or.inl rfl))
                    have h236 : (e 2 3 6 : ℕ) = 1 := one_of_not_zero (fun h236 => reject law 0 2 3 6 h023 h026 h036 h236 (Or.inl rfl))
                    exact reject law 2 3 5 6 h235 h236 h256 h356 (Or.inr rfl)
                  · intro h023
                    have h234 : (e 2 3 4 : ℕ) = 0 := zero_of_not_one (fun h234 => reject law 0 2 3 4 h023 h024 h034 h234 (Or.inr rfl))
                    have h238 : (e 2 3 8 : ℕ) = 0 := zero_of_not_one (fun h238 => reject law 0 2 3 8 h023 h028 h038 h238 (Or.inr rfl))
                    have h123 : (e 1 2 3 : ℕ) = 1 := one_of_not_zero (fun h123 => reject law 1 2 3 4 h123 h124 h134 h234 (Or.inl rfl))
                    exact reject law 1 2 3 8 h123 h128 h138 h238 (Or.inl rfl)
                · intro h013
                  have h134 : (e 1 3 4 : ℕ) = 0 := zero_of_not_one (fun h134 => reject law 0 1 3 4 h013 h014 h034 h134 (Or.inr rfl))
                  have h136 : (e 1 3 6 : ℕ) = 0 := zero_of_not_one (fun h136 => reject law 0 1 3 6 h013 h016 h036 h136 (Or.inr rfl))
                  exact reject law 1 3 4 6 h134 h136 h146 h346 (Or.inl rfl)
              · intro h035
                have h037 : (e 0 3 7 : ℕ) = 0 := zero_of_not_one (fun h037 => reject law 0 3 5 7 h035 h037 h057 h357 (Or.inr rfl))
                apply split_face (e 0 1 3)
                · intro h013
                  have h137 : (e 1 3 7 : ℕ) = 0 := zero_of_not_one (fun h137 => reject law 0 1 3 7 h013 h017 h037 h137 (Or.inl rfl))
                  have h135 : (e 1 3 5 : ℕ) = 1 := one_of_not_zero (fun h135 => reject law 1 3 5 7 h135 h137 h157 h357 (Or.inl rfl))
                  have h136 : (e 1 3 6 : ℕ) = 1 := one_of_not_zero (fun h136 => reject law 1 3 6 7 h136 h137 h167 h367 (Or.inl rfl))
                  exact reject law 1 3 5 6 h135 h136 h156 h356 (Or.inr rfl)
                · intro h013
                  have h134 : (e 1 3 4 : ℕ) = 0 := zero_of_not_one (fun h134 => reject law 0 1 3 4 h013 h014 h034 h134 (Or.inr rfl))
                  have h135 : (e 1 3 5 : ℕ) = 0 := zero_of_not_one (fun h135 => reject law 0 1 3 5 h013 h015 h035 h135 (Or.inr rfl))
                  exact reject law 1 3 4 5 h134 h135 h145 h345 (Or.inl rfl)

theorem excluded_1 (H : Graph) (law : W390LinkVC.CleanLaw (W390FaceLaw.bit H))
    (_fixed : HeavyFixed H)
    (r0 : rowMask (W390FaceLaw.bit H) 0 = 492)
    (r1 : rowMask (W390FaceLaw.bit H) 1 = 658)
    (r2 : rowMask (W390FaceLaw.bit H) 2 = 438)
    (r3 : rowMask (W390FaceLaw.bit H) 3 = 121) : False := by
  let e : Signal := W390FaceLaw.bit H
  have h045 : (e 0 4 5 : ℕ) = 0 := extract_bit e 0 0 r0
  have h046 : (e 0 4 6 : ℕ) = 0 := extract_bit e 0 1 r0
  have h047 : (e 0 4 7 : ℕ) = 1 := extract_bit e 0 2 r0
  have h048 : (e 0 4 8 : ℕ) = 1 := extract_bit e 0 3 r0
  have h057 : (e 0 5 7 : ℕ) = 1 := extract_bit e 0 5 r0
  have h067 : (e 0 6 7 : ℕ) = 1 := extract_bit e 0 7 r0
  have h068 : (e 0 6 8 : ℕ) = 1 := extract_bit e 0 8 r0
  have h078 : (e 0 7 8 : ℕ) = 0 := extract_bit e 0 9 r0
  have h145 : (e 1 4 5 : ℕ) = 0 := extract_bit e 1 0 r1
  have h146 : (e 1 4 6 : ℕ) = 1 := extract_bit e 1 1 r1
  have h147 : (e 1 4 7 : ℕ) = 0 := extract_bit e 1 2 r1
  have h148 : (e 1 4 8 : ℕ) = 0 := extract_bit e 1 3 r1
  have h156 : (e 1 5 6 : ℕ) = 1 := extract_bit e 1 4 r1
  have h157 : (e 1 5 7 : ℕ) = 0 := extract_bit e 1 5 r1
  have h158 : (e 1 5 8 : ℕ) = 0 := extract_bit e 1 6 r1
  have h167 : (e 1 6 7 : ℕ) = 1 := extract_bit e 1 7 r1
  have h168 : (e 1 6 8 : ℕ) = 0 := extract_bit e 1 8 r1
  have h246 : (e 2 4 6 : ℕ) = 1 := extract_bit e 2 1 r2
  have h247 : (e 2 4 7 : ℕ) = 1 := extract_bit e 2 2 r2
  have h248 : (e 2 4 8 : ℕ) = 0 := extract_bit e 2 3 r2
  have h256 : (e 2 5 6 : ℕ) = 1 := extract_bit e 2 4 r2
  have h258 : (e 2 5 8 : ℕ) = 0 := extract_bit e 2 6 r2
  have h267 : (e 2 6 7 : ℕ) = 1 := extract_bit e 2 7 r2
  have h268 : (e 2 6 8 : ℕ) = 1 := extract_bit e 2 8 r2
  have h278 : (e 2 7 8 : ℕ) = 0 := extract_bit e 2 9 r2
  have h345 : (e 3 4 5 : ℕ) = 1 := extract_bit e 3 0 r3
  have h346 : (e 3 4 6 : ℕ) = 0 := extract_bit e 3 1 r3
  have h347 : (e 3 4 7 : ℕ) = 0 := extract_bit e 3 2 r3
  have h348 : (e 3 4 8 : ℕ) = 1 := extract_bit e 3 3 r3
  have h356 : (e 3 5 6 : ℕ) = 1 := extract_bit e 3 4 r3
  have h357 : (e 3 5 7 : ℕ) = 1 := extract_bit e 3 5 r3
  have h367 : (e 3 6 7 : ℕ) = 0 := extract_bit e 3 7 r3
  have h378 : (e 3 7 8 : ℕ) = 0 := extract_bit e 3 9 r3
  apply split_face (e 0 1 4)
  · intro h014
    have h016 : (e 0 1 6 : ℕ) = 1 := one_of_not_zero (fun h016 => reject law 0 1 4 6 h014 h016 h046 h146 (Or.inl rfl))
    have h017 : (e 0 1 7 : ℕ) = 1 := one_of_not_zero (fun h017 => reject law 0 1 4 7 h014 h017 h047 h147 (Or.inl rfl))
    exact reject law 0 1 6 7 h016 h017 h067 h167 (Or.inr rfl)
  · intro h014
    have h015 : (e 0 1 5 : ℕ) = 1 := one_of_not_zero (fun h015 => reject law 0 1 4 5 h014 h015 h045 h145 (Or.inl rfl))
    apply split_face (e 0 1 6)
    · intro h016
      have h018 : (e 0 1 8 : ℕ) = 1 := one_of_not_zero (fun h018 => reject law 0 1 6 8 h016 h018 h068 h168 (Or.inl rfl))
      apply split_face (e 0 1 7)
      · intro h017
        apply split_face (e 0 3 4)
        · intro h034
          have h035 : (e 0 3 5 : ℕ) = 1 := one_of_not_zero (fun h035 => reject law 0 3 4 5 h034 h035 h045 h345 (Or.inl rfl))
          have h037 : (e 0 3 7 : ℕ) = 1 := one_of_not_zero (fun h037 => reject law 0 3 4 7 h034 h037 h047 h347 (Or.inl rfl))
          exact reject law 0 3 5 7 h035 h037 h057 h357 (Or.inr rfl)
        · intro h034
          have h036 : (e 0 3 6 : ℕ) = 1 := one_of_not_zero (fun h036 => reject law 0 3 4 6 h034 h036 h046 h346 (Or.inl rfl))
          have h038 : (e 0 3 8 : ℕ) = 0 := zero_of_not_one (fun h038 => reject law 0 3 4 8 h034 h038 h048 h348 (Or.inr rfl))
          have h037 : (e 0 3 7 : ℕ) = 0 := zero_of_not_one (fun h037 => reject law 0 3 7 8 h037 h038 h078 h378 (Or.inl rfl))
          apply split_face (e 0 3 5)
          · intro h035
            apply split_face (e 0 1 3)
            · intro h013
              have h135 : (e 1 3 5 : ℕ) = 1 := one_of_not_zero (fun h135 => reject law 0 1 3 5 h013 h015 h035 h135 (Or.inl rfl))
              have h136 : (e 1 3 6 : ℕ) = 1 := one_of_not_zero (fun h136 => reject law 0 1 3 6 h013 h016 h036 h136 (Or.inl rfl))
              exact reject law 1 3 5 6 h135 h136 h156 h356 (Or.inr rfl)
            · intro h013
              have h134 : (e 1 3 4 : ℕ) = 0 := zero_of_not_one (fun h134 => reject law 0 1 3 4 h013 h014 h034 h134 (Or.inr rfl))
              have h137 : (e 1 3 7 : ℕ) = 1 := one_of_not_zero (fun h137 => reject law 0 1 3 7 h013 h017 h037 h137 (Or.inl rfl))
              exact reject law 1 3 4 7 h134 h137 h147 h347 (Or.inl rfl)
          · intro h035
            apply split_face (e 0 1 3)
            · intro h013
              have h136 : (e 1 3 6 : ℕ) = 1 := one_of_not_zero (fun h136 => reject law 0 1 3 6 h013 h016 h036 h136 (Or.inl rfl))
              have h137 : (e 1 3 7 : ℕ) = 0 := zero_of_not_one (fun h137 => reject law 0 1 3 7 h013 h017 h037 h137 (Or.inl rfl))
              have h135 : (e 1 3 5 : ℕ) = 0 := zero_of_not_one (fun h135 => reject law 1 3 5 6 h135 h136 h156 h356 (Or.inr rfl))
              exact reject law 1 3 5 7 h135 h137 h157 h357 (Or.inl rfl)
            · intro h013
              have h134 : (e 1 3 4 : ℕ) = 0 := zero_of_not_one (fun h134 => reject law 0 1 3 4 h013 h014 h034 h134 (Or.inr rfl))
              have h135 : (e 1 3 5 : ℕ) = 0 := zero_of_not_one (fun h135 => reject law 0 1 3 5 h013 h015 h035 h135 (Or.inr rfl))
              exact reject law 1 3 4 5 h134 h135 h145 h345 (Or.inl rfl)
      · intro h017
        apply split_face (e 0 2 4)
        · intro h024
          have h026 : (e 0 2 6 : ℕ) = 1 := one_of_not_zero (fun h026 => reject law 0 2 4 6 h024 h026 h046 h246 (Or.inl rfl))
          have h028 : (e 0 2 8 : ℕ) = 1 := one_of_not_zero (fun h028 => reject law 0 2 4 8 h024 h028 h048 h248 (Or.inl rfl))
          exact reject law 0 2 6 8 h026 h028 h068 h268 (Or.inr rfl)
        · intro h024
          have h027 : (e 0 2 7 : ℕ) = 0 := zero_of_not_one (fun h027 => reject law 0 2 4 7 h024 h027 h047 h247 (Or.inr rfl))
          have h028 : (e 0 2 8 : ℕ) = 0 := zero_of_not_one (fun h028 => reject law 0 2 7 8 h027 h028 h078 h278 (Or.inl rfl))
          apply split_face (e 0 2 6)
          · intro h026
            apply split_face (e 0 1 2)
            · intro h012
              have h127 : (e 1 2 7 : ℕ) = 1 := one_of_not_zero (fun h127 => reject law 0 1 2 7 h012 h017 h027 h127 (Or.inl rfl))
              have h128 : (e 1 2 8 : ℕ) = 1 := one_of_not_zero (fun h128 => reject law 0 1 2 8 h012 h018 h028 h128 (Or.inl rfl))
              have h125 : (e 1 2 5 : ℕ) = 1 := one_of_not_zero (fun h125 => reject law 1 2 5 8 h125 h128 h158 h258 (Or.inl rfl))
              apply split_face (e 0 3 4)
              · intro h034
                have h035 : (e 0 3 5 : ℕ) = 1 := one_of_not_zero (fun h035 => reject law 0 3 4 5 h034 h035 h045 h345 (Or.inl rfl))
                have h037 : (e 0 3 7 : ℕ) = 1 := one_of_not_zero (fun h037 => reject law 0 3 4 7 h034 h037 h047 h347 (Or.inl rfl))
                exact reject law 0 3 5 7 h035 h037 h057 h357 (Or.inr rfl)
              · intro h034
                have h036 : (e 0 3 6 : ℕ) = 1 := one_of_not_zero (fun h036 => reject law 0 3 4 6 h034 h036 h046 h346 (Or.inl rfl))
                have h038 : (e 0 3 8 : ℕ) = 0 := zero_of_not_one (fun h038 => reject law 0 3 4 8 h034 h038 h048 h348 (Or.inr rfl))
                have h037 : (e 0 3 7 : ℕ) = 0 := zero_of_not_one (fun h037 => reject law 0 3 7 8 h037 h038 h078 h378 (Or.inl rfl))
                apply split_face (e 0 3 5)
                · intro h035
                  apply split_face (e 0 1 3)
                  · intro h013
                    have h135 : (e 1 3 5 : ℕ) = 1 := one_of_not_zero (fun h135 => reject law 0 1 3 5 h013 h015 h035 h135 (Or.inl rfl))
                    have h136 : (e 1 3 6 : ℕ) = 1 := one_of_not_zero (fun h136 => reject law 0 1 3 6 h013 h016 h036 h136 (Or.inl rfl))
                    exact reject law 1 3 5 6 h135 h136 h156 h356 (Or.inr rfl)
                  · intro h013
                    have h134 : (e 1 3 4 : ℕ) = 0 := zero_of_not_one (fun h134 => reject law 0 1 3 4 h013 h014 h034 h134 (Or.inr rfl))
                    have h135 : (e 1 3 5 : ℕ) = 1 := one_of_not_zero (fun h135 => reject law 1 3 4 5 h134 h135 h145 h345 (Or.inl rfl))
                    have h136 : (e 1 3 6 : ℕ) = 1 := one_of_not_zero (fun h136 => reject law 1 3 4 6 h134 h136 h146 h346 (Or.inl rfl))
                    exact reject law 1 3 5 6 h135 h136 h156 h356 (Or.inr rfl)
                · intro h035
                  apply split_face (e 0 1 3)
                  · intro h013
                    have h136 : (e 1 3 6 : ℕ) = 1 := one_of_not_zero (fun h136 => reject law 0 1 3 6 h013 h016 h036 h136 (Or.inl rfl))
                    have h137 : (e 1 3 7 : ℕ) = 1 := one_of_not_zero (fun h137 => reject law 0 1 3 7 h013 h017 h037 h137 (Or.inl rfl))
                    have h135 : (e 1 3 5 : ℕ) = 0 := zero_of_not_one (fun h135 => reject law 1 3 5 6 h135 h136 h156 h356 (Or.inr rfl))
                    apply split_face (e 0 2 3)
                    · intro h023
                      have h123 : (e 1 2 3 : ℕ) = 0 := zero_of_not_one (fun h123 => reject law 0 1 2 3 h012 h013 h023 h123 (Or.inl rfl))
                      have h236 : (e 2 3 6 : ℕ) = 1 := one_of_not_zero (fun h236 => reject law 0 2 3 6 h023 h026 h036 h236 (Or.inl rfl))
                      have h235 : (e 2 3 5 : ℕ) = 1 := one_of_not_zero (fun h235 => reject law 1 2 3 5 h123 h125 h135 h235 (Or.inl rfl))
                      exact reject law 2 3 5 6 h235 h236 h256 h356 (Or.inr rfl)
                    · intro h023
                      have h123 : (e 1 2 3 : ℕ) = 1 := one_of_not_zero (fun h123 => reject law 0 1 2 3 h012 h013 h023 h123 (Or.inl rfl))
                      have h237 : (e 2 3 7 : ℕ) = 1 := one_of_not_zero (fun h237 => reject law 0 2 3 7 h023 h027 h037 h237 (Or.inl rfl))
                      exact reject law 1 2 3 7 h123 h127 h137 h237 (Or.inr rfl)
                  · intro h013
                    have h134 : (e 1 3 4 : ℕ) = 0 := zero_of_not_one (fun h134 => reject law 0 1 3 4 h013 h014 h034 h134 (Or.inr rfl))
                    have h135 : (e 1 3 5 : ℕ) = 0 := zero_of_not_one (fun h135 => reject law 0 1 3 5 h013 h015 h035 h135 (Or.inr rfl))
                    exact reject law 1 3 4 5 h134 h135 h145 h345 (Or.inl rfl)
            · intro h012
              have h124 : (e 1 2 4 : ℕ) = 0 := zero_of_not_one (fun h124 => reject law 0 1 2 4 h012 h014 h024 h124 (Or.inr rfl))
              have h126 : (e 1 2 6 : ℕ) = 1 := one_of_not_zero (fun h126 => reject law 0 1 2 6 h012 h016 h026 h126 (Or.inl rfl))
              have h127 : (e 1 2 7 : ℕ) = 1 := one_of_not_zero (fun h127 => reject law 1 2 4 7 h124 h127 h147 h247 (Or.inl rfl))
              exact reject law 1 2 6 7 h126 h127 h167 h267 (Or.inr rfl)
          · intro h026
            apply split_face (e 0 1 2)
            · intro h012
              have h126 : (e 1 2 6 : ℕ) = 1 := one_of_not_zero (fun h126 => reject law 0 1 2 6 h012 h016 h026 h126 (Or.inl rfl))
              have h128 : (e 1 2 8 : ℕ) = 1 := one_of_not_zero (fun h128 => reject law 0 1 2 8 h012 h018 h028 h128 (Or.inl rfl))
              have h124 : (e 1 2 4 : ℕ) = 0 := zero_of_not_one (fun h124 => reject law 1 2 4 6 h124 h126 h146 h246 (Or.inr rfl))
              exact reject law 1 2 4 8 h124 h128 h148 h248 (Or.inl rfl)
            · intro h012
              have h124 : (e 1 2 4 : ℕ) = 0 := zero_of_not_one (fun h124 => reject law 0 1 2 4 h012 h014 h024 h124 (Or.inr rfl))
              have h127 : (e 1 2 7 : ℕ) = 1 := one_of_not_zero (fun h127 => reject law 1 2 4 7 h124 h127 h147 h247 (Or.inl rfl))
              have h128 : (e 1 2 8 : ℕ) = 0 := zero_of_not_one (fun h128 => reject law 1 2 4 8 h124 h128 h148 h248 (Or.inl rfl))
              have h126 : (e 1 2 6 : ℕ) = 0 := zero_of_not_one (fun h126 => reject law 1 2 6 7 h126 h127 h167 h267 (Or.inr rfl))
              exact reject law 1 2 6 8 h126 h128 h168 h268 (Or.inl rfl)
    · intro h016
      have h017 : (e 0 1 7 : ℕ) = 0 := zero_of_not_one (fun h017 => reject law 0 1 6 7 h016 h017 h067 h167 (Or.inr rfl))
      apply split_face (e 0 3 4)
      · intro h034
        have h035 : (e 0 3 5 : ℕ) = 1 := one_of_not_zero (fun h035 => reject law 0 3 4 5 h034 h035 h045 h345 (Or.inl rfl))
        have h037 : (e 0 3 7 : ℕ) = 1 := one_of_not_zero (fun h037 => reject law 0 3 4 7 h034 h037 h047 h347 (Or.inl rfl))
        exact reject law 0 3 5 7 h035 h037 h057 h357 (Or.inr rfl)
      · intro h034
        have h036 : (e 0 3 6 : ℕ) = 1 := one_of_not_zero (fun h036 => reject law 0 3 4 6 h034 h036 h046 h346 (Or.inl rfl))
        have h038 : (e 0 3 8 : ℕ) = 0 := zero_of_not_one (fun h038 => reject law 0 3 4 8 h034 h038 h048 h348 (Or.inr rfl))
        have h037 : (e 0 3 7 : ℕ) = 0 := zero_of_not_one (fun h037 => reject law 0 3 7 8 h037 h038 h078 h378 (Or.inl rfl))
        apply split_face (e 0 3 5)
        · intro h035
          apply split_face (e 0 1 3)
          · intro h013
            have h135 : (e 1 3 5 : ℕ) = 1 := one_of_not_zero (fun h135 => reject law 0 1 3 5 h013 h015 h035 h135 (Or.inl rfl))
            have h137 : (e 1 3 7 : ℕ) = 0 := zero_of_not_one (fun h137 => reject law 0 1 3 7 h013 h017 h037 h137 (Or.inl rfl))
            have h136 : (e 1 3 6 : ℕ) = 0 := zero_of_not_one (fun h136 => reject law 1 3 5 6 h135 h136 h156 h356 (Or.inr rfl))
            exact reject law 1 3 6 7 h136 h137 h167 h367 (Or.inl rfl)
          · intro h013
            have h134 : (e 1 3 4 : ℕ) = 0 := zero_of_not_one (fun h134 => reject law 0 1 3 4 h013 h014 h034 h134 (Or.inr rfl))
            have h136 : (e 1 3 6 : ℕ) = 0 := zero_of_not_one (fun h136 => reject law 0 1 3 6 h013 h016 h036 h136 (Or.inr rfl))
            exact reject law 1 3 4 6 h134 h136 h146 h346 (Or.inl rfl)
        · intro h035
          apply split_face (e 0 1 3)
          · intro h013
            have h137 : (e 1 3 7 : ℕ) = 0 := zero_of_not_one (fun h137 => reject law 0 1 3 7 h013 h017 h037 h137 (Or.inl rfl))
            have h135 : (e 1 3 5 : ℕ) = 1 := one_of_not_zero (fun h135 => reject law 1 3 5 7 h135 h137 h157 h357 (Or.inl rfl))
            have h136 : (e 1 3 6 : ℕ) = 1 := one_of_not_zero (fun h136 => reject law 1 3 6 7 h136 h137 h167 h367 (Or.inl rfl))
            exact reject law 1 3 5 6 h135 h136 h156 h356 (Or.inr rfl)
          · intro h013
            have h134 : (e 1 3 4 : ℕ) = 0 := zero_of_not_one (fun h134 => reject law 0 1 3 4 h013 h014 h034 h134 (Or.inr rfl))
            have h135 : (e 1 3 5 : ℕ) = 0 := zero_of_not_one (fun h135 => reject law 0 1 3 5 h013 h015 h035 h135 (Or.inr rfl))
            exact reject law 1 3 4 5 h134 h135 h145 h345 (Or.inl rfl)

theorem excluded_2 (H : Graph) (law : W390LinkVC.CleanLaw (W390FaceLaw.bit H))
    (_fixed : HeavyFixed H)
    (r0 : rowMask (W390FaceLaw.bit H) 0 = 492)
    (_r1 : rowMask (W390FaceLaw.bit H) 1 = 658)
    (r2 : rowMask (W390FaceLaw.bit H) 2 = 822)
    (_r3 : rowMask (W390FaceLaw.bit H) 3 = 121) : False := by
  let e : Signal := W390FaceLaw.bit H
  have h046 : (e 0 4 6 : ℕ) = 0 := extract_bit e 0 1 r0
  have h047 : (e 0 4 7 : ℕ) = 1 := extract_bit e 0 2 r0
  have h048 : (e 0 4 8 : ℕ) = 1 := extract_bit e 0 3 r0
  have h067 : (e 0 6 7 : ℕ) = 1 := extract_bit e 0 7 r0
  have h068 : (e 0 6 8 : ℕ) = 1 := extract_bit e 0 8 r0
  have h078 : (e 0 7 8 : ℕ) = 0 := extract_bit e 0 9 r0
  have h246 : (e 2 4 6 : ℕ) = 1 := extract_bit e 2 1 r2
  have h247 : (e 2 4 7 : ℕ) = 1 := extract_bit e 2 2 r2
  have h248 : (e 2 4 8 : ℕ) = 0 := extract_bit e 2 3 r2
  have h267 : (e 2 6 7 : ℕ) = 0 := extract_bit e 2 7 r2
  have h268 : (e 2 6 8 : ℕ) = 1 := extract_bit e 2 8 r2
  have h278 : (e 2 7 8 : ℕ) = 1 := extract_bit e 2 9 r2
  apply split_face (e 0 2 4)
  · intro h024
    have h026 : (e 0 2 6 : ℕ) = 1 := one_of_not_zero (fun h026 => reject law 0 2 4 6 h024 h026 h046 h246 (Or.inl rfl))
    have h028 : (e 0 2 8 : ℕ) = 1 := one_of_not_zero (fun h028 => reject law 0 2 4 8 h024 h028 h048 h248 (Or.inl rfl))
    exact reject law 0 2 6 8 h026 h028 h068 h268 (Or.inr rfl)
  · intro h024
    have h027 : (e 0 2 7 : ℕ) = 0 := zero_of_not_one (fun h027 => reject law 0 2 4 7 h024 h027 h047 h247 (Or.inr rfl))
    have h026 : (e 0 2 6 : ℕ) = 1 := one_of_not_zero (fun h026 => reject law 0 2 6 7 h026 h027 h067 h267 (Or.inl rfl))
    have h028 : (e 0 2 8 : ℕ) = 0 := zero_of_not_one (fun h028 => reject law 0 2 6 8 h026 h028 h068 h268 (Or.inr rfl))
    exact reject law 0 2 7 8 h027 h028 h078 h278 (Or.inl rfl)

theorem excluded_3 (H : Graph) (law : W390LinkVC.CleanLaw (W390FaceLaw.bit H))
    (_fixed : HeavyFixed H)
    (r0 : rowMask (W390FaceLaw.bit H) 0 = 492)
    (r1 : rowMask (W390FaceLaw.bit H) 1 = 658)
    (_r2 : rowMask (W390FaceLaw.bit H) 2 = 914)
    (r3 : rowMask (W390FaceLaw.bit H) 3 = 57) : False := by
  let e : Signal := W390FaceLaw.bit H
  have h045 : (e 0 4 5 : ℕ) = 0 := extract_bit e 0 0 r0
  have h046 : (e 0 4 6 : ℕ) = 0 := extract_bit e 0 1 r0
  have h047 : (e 0 4 7 : ℕ) = 1 := extract_bit e 0 2 r0
  have h048 : (e 0 4 8 : ℕ) = 1 := extract_bit e 0 3 r0
  have h057 : (e 0 5 7 : ℕ) = 1 := extract_bit e 0 5 r0
  have h058 : (e 0 5 8 : ℕ) = 1 := extract_bit e 0 6 r0
  have h067 : (e 0 6 7 : ℕ) = 1 := extract_bit e 0 7 r0
  have h068 : (e 0 6 8 : ℕ) = 1 := extract_bit e 0 8 r0
  have h078 : (e 0 7 8 : ℕ) = 0 := extract_bit e 0 9 r0
  have h145 : (e 1 4 5 : ℕ) = 0 := extract_bit e 1 0 r1
  have h146 : (e 1 4 6 : ℕ) = 1 := extract_bit e 1 1 r1
  have h147 : (e 1 4 7 : ℕ) = 0 := extract_bit e 1 2 r1
  have h156 : (e 1 5 6 : ℕ) = 1 := extract_bit e 1 4 r1
  have h157 : (e 1 5 7 : ℕ) = 0 := extract_bit e 1 5 r1
  have h158 : (e 1 5 8 : ℕ) = 0 := extract_bit e 1 6 r1
  have h167 : (e 1 6 7 : ℕ) = 1 := extract_bit e 1 7 r1
  have h168 : (e 1 6 8 : ℕ) = 0 := extract_bit e 1 8 r1
  have h345 : (e 3 4 5 : ℕ) = 1 := extract_bit e 3 0 r3
  have h346 : (e 3 4 6 : ℕ) = 0 := extract_bit e 3 1 r3
  have h347 : (e 3 4 7 : ℕ) = 0 := extract_bit e 3 2 r3
  have h348 : (e 3 4 8 : ℕ) = 1 := extract_bit e 3 3 r3
  have h356 : (e 3 5 6 : ℕ) = 1 := extract_bit e 3 4 r3
  have h357 : (e 3 5 7 : ℕ) = 1 := extract_bit e 3 5 r3
  have h358 : (e 3 5 8 : ℕ) = 0 := extract_bit e 3 6 r3
  have h367 : (e 3 6 7 : ℕ) = 0 := extract_bit e 3 7 r3
  have h378 : (e 3 7 8 : ℕ) = 0 := extract_bit e 3 9 r3
  apply split_face (e 0 1 4)
  · intro h014
    have h016 : (e 0 1 6 : ℕ) = 1 := one_of_not_zero (fun h016 => reject law 0 1 4 6 h014 h016 h046 h146 (Or.inl rfl))
    have h017 : (e 0 1 7 : ℕ) = 1 := one_of_not_zero (fun h017 => reject law 0 1 4 7 h014 h017 h047 h147 (Or.inl rfl))
    exact reject law 0 1 6 7 h016 h017 h067 h167 (Or.inr rfl)
  · intro h014
    have h015 : (e 0 1 5 : ℕ) = 1 := one_of_not_zero (fun h015 => reject law 0 1 4 5 h014 h015 h045 h145 (Or.inl rfl))
    apply split_face (e 0 1 6)
    · intro h016
      have h018 : (e 0 1 8 : ℕ) = 1 := one_of_not_zero (fun h018 => reject law 0 1 6 8 h016 h018 h068 h168 (Or.inl rfl))
      apply split_face (e 0 3 4)
      · intro h034
        have h035 : (e 0 3 5 : ℕ) = 1 := one_of_not_zero (fun h035 => reject law 0 3 4 5 h034 h035 h045 h345 (Or.inl rfl))
        have h037 : (e 0 3 7 : ℕ) = 1 := one_of_not_zero (fun h037 => reject law 0 3 4 7 h034 h037 h047 h347 (Or.inl rfl))
        exact reject law 0 3 5 7 h035 h037 h057 h357 (Or.inr rfl)
      · intro h034
        have h036 : (e 0 3 6 : ℕ) = 1 := one_of_not_zero (fun h036 => reject law 0 3 4 6 h034 h036 h046 h346 (Or.inl rfl))
        have h038 : (e 0 3 8 : ℕ) = 0 := zero_of_not_one (fun h038 => reject law 0 3 4 8 h034 h038 h048 h348 (Or.inr rfl))
        have h035 : (e 0 3 5 : ℕ) = 1 := one_of_not_zero (fun h035 => reject law 0 3 5 8 h035 h038 h058 h358 (Or.inl rfl))
        apply split_face (e 0 1 3)
        · intro h013
          have h136 : (e 1 3 6 : ℕ) = 1 := one_of_not_zero (fun h136 => reject law 0 1 3 6 h013 h016 h036 h136 (Or.inl rfl))
          have h138 : (e 1 3 8 : ℕ) = 1 := one_of_not_zero (fun h138 => reject law 0 1 3 8 h013 h018 h038 h138 (Or.inl rfl))
          have h135 : (e 1 3 5 : ℕ) = 0 := zero_of_not_one (fun h135 => reject law 1 3 5 6 h135 h136 h156 h356 (Or.inr rfl))
          exact reject law 1 3 5 8 h135 h138 h158 h358 (Or.inl rfl)
        · intro h013
          have h134 : (e 1 3 4 : ℕ) = 0 := zero_of_not_one (fun h134 => reject law 0 1 3 4 h013 h014 h034 h134 (Or.inr rfl))
          have h135 : (e 1 3 5 : ℕ) = 0 := zero_of_not_one (fun h135 => reject law 0 1 3 5 h013 h015 h035 h135 (Or.inr rfl))
          exact reject law 1 3 4 5 h134 h135 h145 h345 (Or.inl rfl)
    · intro h016
      have h017 : (e 0 1 7 : ℕ) = 0 := zero_of_not_one (fun h017 => reject law 0 1 6 7 h016 h017 h067 h167 (Or.inr rfl))
      apply split_face (e 0 3 4)
      · intro h034
        have h035 : (e 0 3 5 : ℕ) = 1 := one_of_not_zero (fun h035 => reject law 0 3 4 5 h034 h035 h045 h345 (Or.inl rfl))
        have h037 : (e 0 3 7 : ℕ) = 1 := one_of_not_zero (fun h037 => reject law 0 3 4 7 h034 h037 h047 h347 (Or.inl rfl))
        exact reject law 0 3 5 7 h035 h037 h057 h357 (Or.inr rfl)
      · intro h034
        have h038 : (e 0 3 8 : ℕ) = 0 := zero_of_not_one (fun h038 => reject law 0 3 4 8 h034 h038 h048 h348 (Or.inr rfl))
        have h035 : (e 0 3 5 : ℕ) = 1 := one_of_not_zero (fun h035 => reject law 0 3 5 8 h035 h038 h058 h358 (Or.inl rfl))
        have h037 : (e 0 3 7 : ℕ) = 0 := zero_of_not_one (fun h037 => reject law 0 3 7 8 h037 h038 h078 h378 (Or.inl rfl))
        apply split_face (e 0 1 3)
        · intro h013
          have h137 : (e 1 3 7 : ℕ) = 0 := zero_of_not_one (fun h137 => reject law 0 1 3 7 h013 h017 h037 h137 (Or.inl rfl))
          have h135 : (e 1 3 5 : ℕ) = 1 := one_of_not_zero (fun h135 => reject law 1 3 5 7 h135 h137 h157 h357 (Or.inl rfl))
          have h136 : (e 1 3 6 : ℕ) = 1 := one_of_not_zero (fun h136 => reject law 1 3 6 7 h136 h137 h167 h367 (Or.inl rfl))
          exact reject law 1 3 5 6 h135 h136 h156 h356 (Or.inr rfl)
        · intro h013
          have h134 : (e 1 3 4 : ℕ) = 0 := zero_of_not_one (fun h134 => reject law 0 1 3 4 h013 h014 h034 h134 (Or.inr rfl))
          have h135 : (e 1 3 5 : ℕ) = 0 := zero_of_not_one (fun h135 => reject law 0 1 3 5 h013 h015 h035 h135 (Or.inr rfl))
          exact reject law 1 3 4 5 h134 h135 h145 h345 (Or.inl rfl)

theorem excluded_4 (H : Graph) (law : W390LinkVC.CleanLaw (W390FaceLaw.bit H))
    (_fixed : HeavyFixed H)
    (r0 : rowMask (W390FaceLaw.bit H) 0 = 492)
    (r1 : rowMask (W390FaceLaw.bit H) 1 = 658)
    (r2 : rowMask (W390FaceLaw.bit H) 2 = 914)
    (r3 : rowMask (W390FaceLaw.bit H) 3 = 121) : False := by
  let e : Signal := W390FaceLaw.bit H
  have h045 : (e 0 4 5 : ℕ) = 0 := extract_bit e 0 0 r0
  have h046 : (e 0 4 6 : ℕ) = 0 := extract_bit e 0 1 r0
  have h047 : (e 0 4 7 : ℕ) = 1 := extract_bit e 0 2 r0
  have h048 : (e 0 4 8 : ℕ) = 1 := extract_bit e 0 3 r0
  have h057 : (e 0 5 7 : ℕ) = 1 := extract_bit e 0 5 r0
  have h067 : (e 0 6 7 : ℕ) = 1 := extract_bit e 0 7 r0
  have h068 : (e 0 6 8 : ℕ) = 1 := extract_bit e 0 8 r0
  have h078 : (e 0 7 8 : ℕ) = 0 := extract_bit e 0 9 r0
  have h145 : (e 1 4 5 : ℕ) = 0 := extract_bit e 1 0 r1
  have h146 : (e 1 4 6 : ℕ) = 1 := extract_bit e 1 1 r1
  have h147 : (e 1 4 7 : ℕ) = 0 := extract_bit e 1 2 r1
  have h148 : (e 1 4 8 : ℕ) = 0 := extract_bit e 1 3 r1
  have h156 : (e 1 5 6 : ℕ) = 1 := extract_bit e 1 4 r1
  have h157 : (e 1 5 7 : ℕ) = 0 := extract_bit e 1 5 r1
  have h167 : (e 1 6 7 : ℕ) = 1 := extract_bit e 1 7 r1
  have h168 : (e 1 6 8 : ℕ) = 0 := extract_bit e 1 8 r1
  have h178 : (e 1 7 8 : ℕ) = 1 := extract_bit e 1 9 r1
  have h245 : (e 2 4 5 : ℕ) = 0 := extract_bit e 2 0 r2
  have h246 : (e 2 4 6 : ℕ) = 1 := extract_bit e 2 1 r2
  have h247 : (e 2 4 7 : ℕ) = 0 := extract_bit e 2 2 r2
  have h248 : (e 2 4 8 : ℕ) = 0 := extract_bit e 2 3 r2
  have h267 : (e 2 6 7 : ℕ) = 1 := extract_bit e 2 7 r2
  have h268 : (e 2 6 8 : ℕ) = 1 := extract_bit e 2 8 r2
  have h278 : (e 2 7 8 : ℕ) = 1 := extract_bit e 2 9 r2
  have h345 : (e 3 4 5 : ℕ) = 1 := extract_bit e 3 0 r3
  have h346 : (e 3 4 6 : ℕ) = 0 := extract_bit e 3 1 r3
  have h347 : (e 3 4 7 : ℕ) = 0 := extract_bit e 3 2 r3
  have h348 : (e 3 4 8 : ℕ) = 1 := extract_bit e 3 3 r3
  have h356 : (e 3 5 6 : ℕ) = 1 := extract_bit e 3 4 r3
  have h357 : (e 3 5 7 : ℕ) = 1 := extract_bit e 3 5 r3
  have h367 : (e 3 6 7 : ℕ) = 0 := extract_bit e 3 7 r3
  have h378 : (e 3 7 8 : ℕ) = 0 := extract_bit e 3 9 r3
  apply split_face (e 0 1 4)
  · intro h014
    have h016 : (e 0 1 6 : ℕ) = 1 := one_of_not_zero (fun h016 => reject law 0 1 4 6 h014 h016 h046 h146 (Or.inl rfl))
    have h017 : (e 0 1 7 : ℕ) = 1 := one_of_not_zero (fun h017 => reject law 0 1 4 7 h014 h017 h047 h147 (Or.inl rfl))
    exact reject law 0 1 6 7 h016 h017 h067 h167 (Or.inr rfl)
  · intro h014
    have h015 : (e 0 1 5 : ℕ) = 1 := one_of_not_zero (fun h015 => reject law 0 1 4 5 h014 h015 h045 h145 (Or.inl rfl))
    apply split_face (e 0 1 6)
    · intro h016
      apply split_face (e 0 1 7)
      · intro h017
        apply split_face (e 0 3 4)
        · intro h034
          have h035 : (e 0 3 5 : ℕ) = 1 := one_of_not_zero (fun h035 => reject law 0 3 4 5 h034 h035 h045 h345 (Or.inl rfl))
          have h037 : (e 0 3 7 : ℕ) = 1 := one_of_not_zero (fun h037 => reject law 0 3 4 7 h034 h037 h047 h347 (Or.inl rfl))
          exact reject law 0 3 5 7 h035 h037 h057 h357 (Or.inr rfl)
        · intro h034
          have h036 : (e 0 3 6 : ℕ) = 1 := one_of_not_zero (fun h036 => reject law 0 3 4 6 h034 h036 h046 h346 (Or.inl rfl))
          have h038 : (e 0 3 8 : ℕ) = 0 := zero_of_not_one (fun h038 => reject law 0 3 4 8 h034 h038 h048 h348 (Or.inr rfl))
          have h037 : (e 0 3 7 : ℕ) = 0 := zero_of_not_one (fun h037 => reject law 0 3 7 8 h037 h038 h078 h378 (Or.inl rfl))
          apply split_face (e 0 3 5)
          · intro h035
            apply split_face (e 0 1 3)
            · intro h013
              have h135 : (e 1 3 5 : ℕ) = 1 := one_of_not_zero (fun h135 => reject law 0 1 3 5 h013 h015 h035 h135 (Or.inl rfl))
              have h136 : (e 1 3 6 : ℕ) = 1 := one_of_not_zero (fun h136 => reject law 0 1 3 6 h013 h016 h036 h136 (Or.inl rfl))
              exact reject law 1 3 5 6 h135 h136 h156 h356 (Or.inr rfl)
            · intro h013
              have h134 : (e 1 3 4 : ℕ) = 0 := zero_of_not_one (fun h134 => reject law 0 1 3 4 h013 h014 h034 h134 (Or.inr rfl))
              have h137 : (e 1 3 7 : ℕ) = 1 := one_of_not_zero (fun h137 => reject law 0 1 3 7 h013 h017 h037 h137 (Or.inl rfl))
              exact reject law 1 3 4 7 h134 h137 h147 h347 (Or.inl rfl)
          · intro h035
            apply split_face (e 0 1 3)
            · intro h013
              have h136 : (e 1 3 6 : ℕ) = 1 := one_of_not_zero (fun h136 => reject law 0 1 3 6 h013 h016 h036 h136 (Or.inl rfl))
              have h137 : (e 1 3 7 : ℕ) = 0 := zero_of_not_one (fun h137 => reject law 0 1 3 7 h013 h017 h037 h137 (Or.inl rfl))
              have h135 : (e 1 3 5 : ℕ) = 0 := zero_of_not_one (fun h135 => reject law 1 3 5 6 h135 h136 h156 h356 (Or.inr rfl))
              exact reject law 1 3 5 7 h135 h137 h157 h357 (Or.inl rfl)
            · intro h013
              have h134 : (e 1 3 4 : ℕ) = 0 := zero_of_not_one (fun h134 => reject law 0 1 3 4 h013 h014 h034 h134 (Or.inr rfl))
              have h135 : (e 1 3 5 : ℕ) = 0 := zero_of_not_one (fun h135 => reject law 0 1 3 5 h013 h015 h035 h135 (Or.inr rfl))
              exact reject law 1 3 4 5 h134 h135 h145 h345 (Or.inl rfl)
      · intro h017
        apply split_face (e 0 2 4)
        · intro h024
          have h026 : (e 0 2 6 : ℕ) = 1 := one_of_not_zero (fun h026 => reject law 0 2 4 6 h024 h026 h046 h246 (Or.inl rfl))
          have h027 : (e 0 2 7 : ℕ) = 1 := one_of_not_zero (fun h027 => reject law 0 2 4 7 h024 h027 h047 h247 (Or.inl rfl))
          exact reject law 0 2 6 7 h026 h027 h067 h267 (Or.inr rfl)
        · intro h024
          have h025 : (e 0 2 5 : ℕ) = 1 := one_of_not_zero (fun h025 => reject law 0 2 4 5 h024 h025 h045 h245 (Or.inl rfl))
          apply split_face (e 0 2 6)
          · intro h026
            apply split_face (e 0 1 2)
            · intro h012
              have h126 : (e 1 2 6 : ℕ) = 0 := zero_of_not_one (fun h126 => reject law 0 1 2 6 h012 h016 h026 h126 (Or.inl rfl))
              have h128 : (e 1 2 8 : ℕ) = 1 := one_of_not_zero (fun h128 => reject law 1 2 6 8 h126 h128 h168 h268 (Or.inl rfl))
              have h127 : (e 1 2 7 : ℕ) = 0 := zero_of_not_one (fun h127 => reject law 1 2 7 8 h127 h128 h178 h278 (Or.inr rfl))
              have h124 : (e 1 2 4 : ℕ) = 0 := zero_of_not_one (fun h124 => reject law 1 2 4 7 h124 h127 h147 h247 (Or.inl rfl))
              exact reject law 1 2 4 8 h124 h128 h148 h248 (Or.inl rfl)
            · intro h012
              have h124 : (e 1 2 4 : ℕ) = 0 := zero_of_not_one (fun h124 => reject law 0 1 2 4 h012 h014 h024 h124 (Or.inr rfl))
              have h125 : (e 1 2 5 : ℕ) = 0 := zero_of_not_one (fun h125 => reject law 0 1 2 5 h012 h015 h025 h125 (Or.inr rfl))
              have h126 : (e 1 2 6 : ℕ) = 1 := one_of_not_zero (fun h126 => reject law 0 1 2 6 h012 h016 h026 h126 (Or.inl rfl))
              apply split_face (e 0 3 4)
              · intro h034
                have h035 : (e 0 3 5 : ℕ) = 1 := one_of_not_zero (fun h035 => reject law 0 3 4 5 h034 h035 h045 h345 (Or.inl rfl))
                have h037 : (e 0 3 7 : ℕ) = 1 := one_of_not_zero (fun h037 => reject law 0 3 4 7 h034 h037 h047 h347 (Or.inl rfl))
                exact reject law 0 3 5 7 h035 h037 h057 h357 (Or.inr rfl)
              · intro h034
                have h036 : (e 0 3 6 : ℕ) = 1 := one_of_not_zero (fun h036 => reject law 0 3 4 6 h034 h036 h046 h346 (Or.inl rfl))
                have h038 : (e 0 3 8 : ℕ) = 0 := zero_of_not_one (fun h038 => reject law 0 3 4 8 h034 h038 h048 h348 (Or.inr rfl))
                have h037 : (e 0 3 7 : ℕ) = 0 := zero_of_not_one (fun h037 => reject law 0 3 7 8 h037 h038 h078 h378 (Or.inl rfl))
                apply split_face (e 0 3 5)
                · intro h035
                  apply split_face (e 0 1 3)
                  · intro h013
                    have h135 : (e 1 3 5 : ℕ) = 1 := one_of_not_zero (fun h135 => reject law 0 1 3 5 h013 h015 h035 h135 (Or.inl rfl))
                    have h136 : (e 1 3 6 : ℕ) = 1 := one_of_not_zero (fun h136 => reject law 0 1 3 6 h013 h016 h036 h136 (Or.inl rfl))
                    exact reject law 1 3 5 6 h135 h136 h156 h356 (Or.inr rfl)
                  · intro h013
                    have h134 : (e 1 3 4 : ℕ) = 0 := zero_of_not_one (fun h134 => reject law 0 1 3 4 h013 h014 h034 h134 (Or.inr rfl))
                    have h135 : (e 1 3 5 : ℕ) = 1 := one_of_not_zero (fun h135 => reject law 1 3 4 5 h134 h135 h145 h345 (Or.inl rfl))
                    have h136 : (e 1 3 6 : ℕ) = 1 := one_of_not_zero (fun h136 => reject law 1 3 4 6 h134 h136 h146 h346 (Or.inl rfl))
                    exact reject law 1 3 5 6 h135 h136 h156 h356 (Or.inr rfl)
                · intro h035
                  apply split_face (e 0 1 3)
                  · intro h013
                    have h136 : (e 1 3 6 : ℕ) = 1 := one_of_not_zero (fun h136 => reject law 0 1 3 6 h013 h016 h036 h136 (Or.inl rfl))
                    have h137 : (e 1 3 7 : ℕ) = 1 := one_of_not_zero (fun h137 => reject law 0 1 3 7 h013 h017 h037 h137 (Or.inl rfl))
                    have h134 : (e 1 3 4 : ℕ) = 1 := one_of_not_zero (fun h134 => reject law 1 3 4 7 h134 h137 h147 h347 (Or.inl rfl))
                    have h135 : (e 1 3 5 : ℕ) = 0 := zero_of_not_one (fun h135 => reject law 1 3 5 6 h135 h136 h156 h356 (Or.inr rfl))
                    apply split_face (e 0 2 3)
                    · intro h023
                      have h123 : (e 1 2 3 : ℕ) = 1 := one_of_not_zero (fun h123 => reject law 0 1 2 3 h012 h013 h023 h123 (Or.inl rfl))
                      have h236 : (e 2 3 6 : ℕ) = 1 := one_of_not_zero (fun h236 => reject law 0 2 3 6 h023 h026 h036 h236 (Or.inl rfl))
                      exact reject law 1 2 3 6 h123 h126 h136 h236 (Or.inr rfl)
                    · intro h023
                      have h234 : (e 2 3 4 : ℕ) = 0 := zero_of_not_one (fun h234 => reject law 0 2 3 4 h023 h024 h034 h234 (Or.inr rfl))
                      have h235 : (e 2 3 5 : ℕ) = 0 := zero_of_not_one (fun h235 => reject law 0 2 3 5 h023 h025 h035 h235 (Or.inr rfl))
                      have h123 : (e 1 2 3 : ℕ) = 1 := one_of_not_zero (fun h123 => reject law 1 2 3 4 h123 h124 h134 h234 (Or.inl rfl))
                      exact reject law 1 2 3 5 h123 h125 h135 h235 (Or.inl rfl)
                  · intro h013
                    have h134 : (e 1 3 4 : ℕ) = 0 := zero_of_not_one (fun h134 => reject law 0 1 3 4 h013 h014 h034 h134 (Or.inr rfl))
                    have h135 : (e 1 3 5 : ℕ) = 0 := zero_of_not_one (fun h135 => reject law 0 1 3 5 h013 h015 h035 h135 (Or.inr rfl))
                    exact reject law 1 3 4 5 h134 h135 h145 h345 (Or.inl rfl)
          · intro h026
            have h027 : (e 0 2 7 : ℕ) = 0 := zero_of_not_one (fun h027 => reject law 0 2 6 7 h026 h027 h067 h267 (Or.inr rfl))
            have h028 : (e 0 2 8 : ℕ) = 0 := zero_of_not_one (fun h028 => reject law 0 2 6 8 h026 h028 h068 h268 (Or.inr rfl))
            exact reject law 0 2 7 8 h027 h028 h078 h278 (Or.inl rfl)
    · intro h016
      have h017 : (e 0 1 7 : ℕ) = 0 := zero_of_not_one (fun h017 => reject law 0 1 6 7 h016 h017 h067 h167 (Or.inr rfl))
      apply split_face (e 0 3 4)
      · intro h034
        have h035 : (e 0 3 5 : ℕ) = 1 := one_of_not_zero (fun h035 => reject law 0 3 4 5 h034 h035 h045 h345 (Or.inl rfl))
        have h037 : (e 0 3 7 : ℕ) = 1 := one_of_not_zero (fun h037 => reject law 0 3 4 7 h034 h037 h047 h347 (Or.inl rfl))
        exact reject law 0 3 5 7 h035 h037 h057 h357 (Or.inr rfl)
      · intro h034
        have h036 : (e 0 3 6 : ℕ) = 1 := one_of_not_zero (fun h036 => reject law 0 3 4 6 h034 h036 h046 h346 (Or.inl rfl))
        have h038 : (e 0 3 8 : ℕ) = 0 := zero_of_not_one (fun h038 => reject law 0 3 4 8 h034 h038 h048 h348 (Or.inr rfl))
        have h037 : (e 0 3 7 : ℕ) = 0 := zero_of_not_one (fun h037 => reject law 0 3 7 8 h037 h038 h078 h378 (Or.inl rfl))
        apply split_face (e 0 3 5)
        · intro h035
          apply split_face (e 0 1 3)
          · intro h013
            have h135 : (e 1 3 5 : ℕ) = 1 := one_of_not_zero (fun h135 => reject law 0 1 3 5 h013 h015 h035 h135 (Or.inl rfl))
            have h137 : (e 1 3 7 : ℕ) = 0 := zero_of_not_one (fun h137 => reject law 0 1 3 7 h013 h017 h037 h137 (Or.inl rfl))
            have h136 : (e 1 3 6 : ℕ) = 0 := zero_of_not_one (fun h136 => reject law 1 3 5 6 h135 h136 h156 h356 (Or.inr rfl))
            exact reject law 1 3 6 7 h136 h137 h167 h367 (Or.inl rfl)
          · intro h013
            have h134 : (e 1 3 4 : ℕ) = 0 := zero_of_not_one (fun h134 => reject law 0 1 3 4 h013 h014 h034 h134 (Or.inr rfl))
            have h136 : (e 1 3 6 : ℕ) = 0 := zero_of_not_one (fun h136 => reject law 0 1 3 6 h013 h016 h036 h136 (Or.inr rfl))
            exact reject law 1 3 4 6 h134 h136 h146 h346 (Or.inl rfl)
        · intro h035
          apply split_face (e 0 1 3)
          · intro h013
            have h137 : (e 1 3 7 : ℕ) = 0 := zero_of_not_one (fun h137 => reject law 0 1 3 7 h013 h017 h037 h137 (Or.inl rfl))
            have h135 : (e 1 3 5 : ℕ) = 1 := one_of_not_zero (fun h135 => reject law 1 3 5 7 h135 h137 h157 h357 (Or.inl rfl))
            have h136 : (e 1 3 6 : ℕ) = 1 := one_of_not_zero (fun h136 => reject law 1 3 6 7 h136 h137 h167 h367 (Or.inl rfl))
            exact reject law 1 3 5 6 h135 h136 h156 h356 (Or.inr rfl)
          · intro h013
            have h134 : (e 1 3 4 : ℕ) = 0 := zero_of_not_one (fun h134 => reject law 0 1 3 4 h013 h014 h034 h134 (Or.inr rfl))
            have h135 : (e 1 3 5 : ℕ) = 0 := zero_of_not_one (fun h135 => reject law 0 1 3 5 h013 h015 h035 h135 (Or.inr rfl))
            exact reject law 1 3 4 5 h134 h135 h145 h345 (Or.inl rfl)

theorem excluded_5 (H : Graph) (law : W390LinkVC.CleanLaw (W390FaceLaw.bit H))
    (_fixed : HeavyFixed H)
    (r0 : rowMask (W390FaceLaw.bit H) 0 = 492)
    (r1 : rowMask (W390FaceLaw.bit H) 1 = 658)
    (_r2 : rowMask (W390FaceLaw.bit H) 2 = 914)
    (r3 : rowMask (W390FaceLaw.bit H) 3 = 127) : False := by
  let e : Signal := W390FaceLaw.bit H
  have h045 : (e 0 4 5 : ℕ) = 0 := extract_bit e 0 0 r0
  have h046 : (e 0 4 6 : ℕ) = 0 := extract_bit e 0 1 r0
  have h047 : (e 0 4 7 : ℕ) = 1 := extract_bit e 0 2 r0
  have h057 : (e 0 5 7 : ℕ) = 1 := extract_bit e 0 5 r0
  have h067 : (e 0 6 7 : ℕ) = 1 := extract_bit e 0 7 r0
  have h145 : (e 1 4 5 : ℕ) = 0 := extract_bit e 1 0 r1
  have h146 : (e 1 4 6 : ℕ) = 1 := extract_bit e 1 1 r1
  have h147 : (e 1 4 7 : ℕ) = 0 := extract_bit e 1 2 r1
  have h148 : (e 1 4 8 : ℕ) = 0 := extract_bit e 1 3 r1
  have h156 : (e 1 5 6 : ℕ) = 1 := extract_bit e 1 4 r1
  have h158 : (e 1 5 8 : ℕ) = 0 := extract_bit e 1 6 r1
  have h167 : (e 1 6 7 : ℕ) = 1 := extract_bit e 1 7 r1
  have h168 : (e 1 6 8 : ℕ) = 0 := extract_bit e 1 8 r1
  have h345 : (e 3 4 5 : ℕ) = 1 := extract_bit e 3 0 r3
  have h346 : (e 3 4 6 : ℕ) = 1 := extract_bit e 3 1 r3
  have h347 : (e 3 4 7 : ℕ) = 1 := extract_bit e 3 2 r3
  have h348 : (e 3 4 8 : ℕ) = 1 := extract_bit e 3 3 r3
  have h356 : (e 3 5 6 : ℕ) = 1 := extract_bit e 3 4 r3
  have h357 : (e 3 5 7 : ℕ) = 1 := extract_bit e 3 5 r3
  have h358 : (e 3 5 8 : ℕ) = 1 := extract_bit e 3 6 r3
  have h367 : (e 3 6 7 : ℕ) = 0 := extract_bit e 3 7 r3
  have h368 : (e 3 6 8 : ℕ) = 0 := extract_bit e 3 8 r3
  apply split_face (e 0 1 4)
  · intro h014
    have h016 : (e 0 1 6 : ℕ) = 1 := one_of_not_zero (fun h016 => reject law 0 1 4 6 h014 h016 h046 h146 (Or.inl rfl))
    have h017 : (e 0 1 7 : ℕ) = 1 := one_of_not_zero (fun h017 => reject law 0 1 4 7 h014 h017 h047 h147 (Or.inl rfl))
    exact reject law 0 1 6 7 h016 h017 h067 h167 (Or.inr rfl)
  · intro h014
    have h015 : (e 0 1 5 : ℕ) = 1 := one_of_not_zero (fun h015 => reject law 0 1 4 5 h014 h015 h045 h145 (Or.inl rfl))
    apply split_face (e 0 1 6)
    · intro h016
      apply split_face (e 0 3 4)
      · intro h034
        have h035 : (e 0 3 5 : ℕ) = 1 := one_of_not_zero (fun h035 => reject law 0 3 4 5 h034 h035 h045 h345 (Or.inl rfl))
        have h036 : (e 0 3 6 : ℕ) = 1 := one_of_not_zero (fun h036 => reject law 0 3 4 6 h034 h036 h046 h346 (Or.inl rfl))
        apply split_face (e 0 1 3)
        · intro h013
          have h134 : (e 1 3 4 : ℕ) = 1 := one_of_not_zero (fun h134 => reject law 0 1 3 4 h013 h014 h034 h134 (Or.inl rfl))
          have h136 : (e 1 3 6 : ℕ) = 1 := one_of_not_zero (fun h136 => reject law 0 1 3 6 h013 h016 h036 h136 (Or.inl rfl))
          exact reject law 1 3 4 6 h134 h136 h146 h346 (Or.inr rfl)
        · intro h013
          have h135 : (e 1 3 5 : ℕ) = 0 := zero_of_not_one (fun h135 => reject law 0 1 3 5 h013 h015 h035 h135 (Or.inr rfl))
          have h134 : (e 1 3 4 : ℕ) = 1 := one_of_not_zero (fun h134 => reject law 1 3 4 5 h134 h135 h145 h345 (Or.inl rfl))
          have h136 : (e 1 3 6 : ℕ) = 0 := zero_of_not_one (fun h136 => reject law 1 3 4 6 h134 h136 h146 h346 (Or.inr rfl))
          have h138 : (e 1 3 8 : ℕ) = 1 := one_of_not_zero (fun h138 => reject law 1 3 5 8 h135 h138 h158 h358 (Or.inl rfl))
          exact reject law 1 3 6 8 h136 h138 h168 h368 (Or.inl rfl)
      · intro h034
        have h037 : (e 0 3 7 : ℕ) = 0 := zero_of_not_one (fun h037 => reject law 0 3 4 7 h034 h037 h047 h347 (Or.inr rfl))
        have h036 : (e 0 3 6 : ℕ) = 1 := one_of_not_zero (fun h036 => reject law 0 3 6 7 h036 h037 h067 h367 (Or.inl rfl))
        apply split_face (e 0 3 5)
        · intro h035
          apply split_face (e 0 1 3)
          · intro h013
            have h135 : (e 1 3 5 : ℕ) = 1 := one_of_not_zero (fun h135 => reject law 0 1 3 5 h013 h015 h035 h135 (Or.inl rfl))
            have h136 : (e 1 3 6 : ℕ) = 1 := one_of_not_zero (fun h136 => reject law 0 1 3 6 h013 h016 h036 h136 (Or.inl rfl))
            exact reject law 1 3 5 6 h135 h136 h156 h356 (Or.inr rfl)
          · intro h013
            have h134 : (e 1 3 4 : ℕ) = 0 := zero_of_not_one (fun h134 => reject law 0 1 3 4 h013 h014 h034 h134 (Or.inr rfl))
            have h135 : (e 1 3 5 : ℕ) = 1 := one_of_not_zero (fun h135 => reject law 1 3 4 5 h134 h135 h145 h345 (Or.inl rfl))
            have h138 : (e 1 3 8 : ℕ) = 1 := one_of_not_zero (fun h138 => reject law 1 3 4 8 h134 h138 h148 h348 (Or.inl rfl))
            have h136 : (e 1 3 6 : ℕ) = 0 := zero_of_not_one (fun h136 => reject law 1 3 5 6 h135 h136 h156 h356 (Or.inr rfl))
            exact reject law 1 3 6 8 h136 h138 h168 h368 (Or.inl rfl)
        · intro h035
          apply split_face (e 0 1 3)
          · intro h013
            have h136 : (e 1 3 6 : ℕ) = 1 := one_of_not_zero (fun h136 => reject law 0 1 3 6 h013 h016 h036 h136 (Or.inl rfl))
            have h134 : (e 1 3 4 : ℕ) = 0 := zero_of_not_one (fun h134 => reject law 1 3 4 6 h134 h136 h146 h346 (Or.inr rfl))
            have h135 : (e 1 3 5 : ℕ) = 0 := zero_of_not_one (fun h135 => reject law 1 3 5 6 h135 h136 h156 h356 (Or.inr rfl))
            exact reject law 1 3 4 5 h134 h135 h145 h345 (Or.inl rfl)
          · intro h013
            have h134 : (e 1 3 4 : ℕ) = 0 := zero_of_not_one (fun h134 => reject law 0 1 3 4 h013 h014 h034 h134 (Or.inr rfl))
            have h135 : (e 1 3 5 : ℕ) = 0 := zero_of_not_one (fun h135 => reject law 0 1 3 5 h013 h015 h035 h135 (Or.inr rfl))
            exact reject law 1 3 4 5 h134 h135 h145 h345 (Or.inl rfl)
    · intro h016
      have h017 : (e 0 1 7 : ℕ) = 0 := zero_of_not_one (fun h017 => reject law 0 1 6 7 h016 h017 h067 h167 (Or.inr rfl))
      apply split_face (e 0 3 4)
      · intro h034
        have h035 : (e 0 3 5 : ℕ) = 1 := one_of_not_zero (fun h035 => reject law 0 3 4 5 h034 h035 h045 h345 (Or.inl rfl))
        have h036 : (e 0 3 6 : ℕ) = 1 := one_of_not_zero (fun h036 => reject law 0 3 4 6 h034 h036 h046 h346 (Or.inl rfl))
        have h037 : (e 0 3 7 : ℕ) = 0 := zero_of_not_one (fun h037 => reject law 0 3 5 7 h035 h037 h057 h357 (Or.inr rfl))
        apply split_face (e 0 1 3)
        · intro h013
          have h134 : (e 1 3 4 : ℕ) = 1 := one_of_not_zero (fun h134 => reject law 0 1 3 4 h013 h014 h034 h134 (Or.inl rfl))
          have h137 : (e 1 3 7 : ℕ) = 0 := zero_of_not_one (fun h137 => reject law 0 1 3 7 h013 h017 h037 h137 (Or.inl rfl))
          have h136 : (e 1 3 6 : ℕ) = 0 := zero_of_not_one (fun h136 => reject law 1 3 4 6 h134 h136 h146 h346 (Or.inr rfl))
          exact reject law 1 3 6 7 h136 h137 h167 h367 (Or.inl rfl)
        · intro h013
          have h135 : (e 1 3 5 : ℕ) = 0 := zero_of_not_one (fun h135 => reject law 0 1 3 5 h013 h015 h035 h135 (Or.inr rfl))
          have h136 : (e 1 3 6 : ℕ) = 0 := zero_of_not_one (fun h136 => reject law 0 1 3 6 h013 h016 h036 h136 (Or.inr rfl))
          have h138 : (e 1 3 8 : ℕ) = 1 := one_of_not_zero (fun h138 => reject law 1 3 5 8 h135 h138 h158 h358 (Or.inl rfl))
          exact reject law 1 3 6 8 h136 h138 h168 h368 (Or.inl rfl)
      · intro h034
        have h037 : (e 0 3 7 : ℕ) = 0 := zero_of_not_one (fun h037 => reject law 0 3 4 7 h034 h037 h047 h347 (Or.inr rfl))
        have h036 : (e 0 3 6 : ℕ) = 1 := one_of_not_zero (fun h036 => reject law 0 3 6 7 h036 h037 h067 h367 (Or.inl rfl))
        apply split_face (e 0 3 5)
        · intro h035
          apply split_face (e 0 1 3)
          · intro h013
            have h135 : (e 1 3 5 : ℕ) = 1 := one_of_not_zero (fun h135 => reject law 0 1 3 5 h013 h015 h035 h135 (Or.inl rfl))
            have h137 : (e 1 3 7 : ℕ) = 0 := zero_of_not_one (fun h137 => reject law 0 1 3 7 h013 h017 h037 h137 (Or.inl rfl))
            have h136 : (e 1 3 6 : ℕ) = 0 := zero_of_not_one (fun h136 => reject law 1 3 5 6 h135 h136 h156 h356 (Or.inr rfl))
            exact reject law 1 3 6 7 h136 h137 h167 h367 (Or.inl rfl)
          · intro h013
            have h134 : (e 1 3 4 : ℕ) = 0 := zero_of_not_one (fun h134 => reject law 0 1 3 4 h013 h014 h034 h134 (Or.inr rfl))
            have h136 : (e 1 3 6 : ℕ) = 0 := zero_of_not_one (fun h136 => reject law 0 1 3 6 h013 h016 h036 h136 (Or.inr rfl))
            have h138 : (e 1 3 8 : ℕ) = 1 := one_of_not_zero (fun h138 => reject law 1 3 4 8 h134 h138 h148 h348 (Or.inl rfl))
            exact reject law 1 3 6 8 h136 h138 h168 h368 (Or.inl rfl)
        · intro h035
          apply split_face (e 0 1 3)
          · intro h013
            have h137 : (e 1 3 7 : ℕ) = 0 := zero_of_not_one (fun h137 => reject law 0 1 3 7 h013 h017 h037 h137 (Or.inl rfl))
            have h134 : (e 1 3 4 : ℕ) = 1 := one_of_not_zero (fun h134 => reject law 1 3 4 7 h134 h137 h147 h347 (Or.inl rfl))
            have h136 : (e 1 3 6 : ℕ) = 1 := one_of_not_zero (fun h136 => reject law 1 3 6 7 h136 h137 h167 h367 (Or.inl rfl))
            exact reject law 1 3 4 6 h134 h136 h146 h346 (Or.inr rfl)
          · intro h013
            have h134 : (e 1 3 4 : ℕ) = 0 := zero_of_not_one (fun h134 => reject law 0 1 3 4 h013 h014 h034 h134 (Or.inr rfl))
            have h135 : (e 1 3 5 : ℕ) = 0 := zero_of_not_one (fun h135 => reject law 0 1 3 5 h013 h015 h035 h135 (Or.inr rfl))
            exact reject law 1 3 4 5 h134 h135 h145 h345 (Or.inl rfl)

theorem excluded_6 (H : Graph) (law : W390LinkVC.CleanLaw (W390FaceLaw.bit H))
    (_fixed : HeavyFixed H)
    (r0 : rowMask (W390FaceLaw.bit H) 0 = 492)
    (r1 : rowMask (W390FaceLaw.bit H) 1 = 658)
    (r2 : rowMask (W390FaceLaw.bit H) 2 = 950)
    (r3 : rowMask (W390FaceLaw.bit H) 3 = 57) : False := by
  let e : Signal := W390FaceLaw.bit H
  have h045 : (e 0 4 5 : ℕ) = 0 := extract_bit e 0 0 r0
  have h046 : (e 0 4 6 : ℕ) = 0 := extract_bit e 0 1 r0
  have h047 : (e 0 4 7 : ℕ) = 1 := extract_bit e 0 2 r0
  have h048 : (e 0 4 8 : ℕ) = 1 := extract_bit e 0 3 r0
  have h057 : (e 0 5 7 : ℕ) = 1 := extract_bit e 0 5 r0
  have h058 : (e 0 5 8 : ℕ) = 1 := extract_bit e 0 6 r0
  have h067 : (e 0 6 7 : ℕ) = 1 := extract_bit e 0 7 r0
  have h068 : (e 0 6 8 : ℕ) = 1 := extract_bit e 0 8 r0
  have h078 : (e 0 7 8 : ℕ) = 0 := extract_bit e 0 9 r0
  have h145 : (e 1 4 5 : ℕ) = 0 := extract_bit e 1 0 r1
  have h146 : (e 1 4 6 : ℕ) = 1 := extract_bit e 1 1 r1
  have h147 : (e 1 4 7 : ℕ) = 0 := extract_bit e 1 2 r1
  have h156 : (e 1 5 6 : ℕ) = 1 := extract_bit e 1 4 r1
  have h157 : (e 1 5 7 : ℕ) = 0 := extract_bit e 1 5 r1
  have h167 : (e 1 6 7 : ℕ) = 1 := extract_bit e 1 7 r1
  have h168 : (e 1 6 8 : ℕ) = 0 := extract_bit e 1 8 r1
  have h178 : (e 1 7 8 : ℕ) = 1 := extract_bit e 1 9 r1
  have h246 : (e 2 4 6 : ℕ) = 1 := extract_bit e 2 1 r2
  have h247 : (e 2 4 7 : ℕ) = 1 := extract_bit e 2 2 r2
  have h248 : (e 2 4 8 : ℕ) = 0 := extract_bit e 2 3 r2
  have h267 : (e 2 6 7 : ℕ) = 1 := extract_bit e 2 7 r2
  have h268 : (e 2 6 8 : ℕ) = 1 := extract_bit e 2 8 r2
  have h278 : (e 2 7 8 : ℕ) = 1 := extract_bit e 2 9 r2
  have h345 : (e 3 4 5 : ℕ) = 1 := extract_bit e 3 0 r3
  have h346 : (e 3 4 6 : ℕ) = 0 := extract_bit e 3 1 r3
  have h347 : (e 3 4 7 : ℕ) = 0 := extract_bit e 3 2 r3
  have h348 : (e 3 4 8 : ℕ) = 1 := extract_bit e 3 3 r3
  have h356 : (e 3 5 6 : ℕ) = 1 := extract_bit e 3 4 r3
  have h357 : (e 3 5 7 : ℕ) = 1 := extract_bit e 3 5 r3
  have h358 : (e 3 5 8 : ℕ) = 0 := extract_bit e 3 6 r3
  have h378 : (e 3 7 8 : ℕ) = 0 := extract_bit e 3 9 r3
  apply split_face (e 0 1 4)
  · intro h014
    have h016 : (e 0 1 6 : ℕ) = 1 := one_of_not_zero (fun h016 => reject law 0 1 4 6 h014 h016 h046 h146 (Or.inl rfl))
    have h017 : (e 0 1 7 : ℕ) = 1 := one_of_not_zero (fun h017 => reject law 0 1 4 7 h014 h017 h047 h147 (Or.inl rfl))
    exact reject law 0 1 6 7 h016 h017 h067 h167 (Or.inr rfl)
  · intro h014
    have h015 : (e 0 1 5 : ℕ) = 1 := one_of_not_zero (fun h015 => reject law 0 1 4 5 h014 h015 h045 h145 (Or.inl rfl))
    apply split_face (e 0 1 6)
    · intro h016
      apply split_face (e 0 1 7)
      · intro h017
        apply split_face (e 0 3 4)
        · intro h034
          have h035 : (e 0 3 5 : ℕ) = 1 := one_of_not_zero (fun h035 => reject law 0 3 4 5 h034 h035 h045 h345 (Or.inl rfl))
          have h037 : (e 0 3 7 : ℕ) = 1 := one_of_not_zero (fun h037 => reject law 0 3 4 7 h034 h037 h047 h347 (Or.inl rfl))
          exact reject law 0 3 5 7 h035 h037 h057 h357 (Or.inr rfl)
        · intro h034
          have h036 : (e 0 3 6 : ℕ) = 1 := one_of_not_zero (fun h036 => reject law 0 3 4 6 h034 h036 h046 h346 (Or.inl rfl))
          have h038 : (e 0 3 8 : ℕ) = 0 := zero_of_not_one (fun h038 => reject law 0 3 4 8 h034 h038 h048 h348 (Or.inr rfl))
          have h035 : (e 0 3 5 : ℕ) = 1 := one_of_not_zero (fun h035 => reject law 0 3 5 8 h035 h038 h058 h358 (Or.inl rfl))
          have h037 : (e 0 3 7 : ℕ) = 0 := zero_of_not_one (fun h037 => reject law 0 3 7 8 h037 h038 h078 h378 (Or.inl rfl))
          apply split_face (e 0 1 3)
          · intro h013
            have h136 : (e 1 3 6 : ℕ) = 1 := one_of_not_zero (fun h136 => reject law 0 1 3 6 h013 h016 h036 h136 (Or.inl rfl))
            have h137 : (e 1 3 7 : ℕ) = 0 := zero_of_not_one (fun h137 => reject law 0 1 3 7 h013 h017 h037 h137 (Or.inl rfl))
            have h135 : (e 1 3 5 : ℕ) = 0 := zero_of_not_one (fun h135 => reject law 1 3 5 6 h135 h136 h156 h356 (Or.inr rfl))
            exact reject law 1 3 5 7 h135 h137 h157 h357 (Or.inl rfl)
          · intro h013
            have h134 : (e 1 3 4 : ℕ) = 0 := zero_of_not_one (fun h134 => reject law 0 1 3 4 h013 h014 h034 h134 (Or.inr rfl))
            have h135 : (e 1 3 5 : ℕ) = 0 := zero_of_not_one (fun h135 => reject law 0 1 3 5 h013 h015 h035 h135 (Or.inr rfl))
            exact reject law 1 3 4 5 h134 h135 h145 h345 (Or.inl rfl)
      · intro h017
        apply split_face (e 0 2 4)
        · intro h024
          have h026 : (e 0 2 6 : ℕ) = 1 := one_of_not_zero (fun h026 => reject law 0 2 4 6 h024 h026 h046 h246 (Or.inl rfl))
          have h028 : (e 0 2 8 : ℕ) = 1 := one_of_not_zero (fun h028 => reject law 0 2 4 8 h024 h028 h048 h248 (Or.inl rfl))
          exact reject law 0 2 6 8 h026 h028 h068 h268 (Or.inr rfl)
        · intro h024
          have h027 : (e 0 2 7 : ℕ) = 0 := zero_of_not_one (fun h027 => reject law 0 2 4 7 h024 h027 h047 h247 (Or.inr rfl))
          have h028 : (e 0 2 8 : ℕ) = 1 := one_of_not_zero (fun h028 => reject law 0 2 7 8 h027 h028 h078 h278 (Or.inl rfl))
          have h026 : (e 0 2 6 : ℕ) = 0 := zero_of_not_one (fun h026 => reject law 0 2 6 8 h026 h028 h068 h268 (Or.inr rfl))
          apply split_face (e 0 1 2)
          · intro h012
            have h126 : (e 1 2 6 : ℕ) = 0 := zero_of_not_one (fun h126 => reject law 0 1 2 6 h012 h016 h026 h126 (Or.inl rfl))
            have h127 : (e 1 2 7 : ℕ) = 1 := one_of_not_zero (fun h127 => reject law 0 1 2 7 h012 h017 h027 h127 (Or.inl rfl))
            have h128 : (e 1 2 8 : ℕ) = 1 := one_of_not_zero (fun h128 => reject law 1 2 6 8 h126 h128 h168 h268 (Or.inl rfl))
            exact reject law 1 2 7 8 h127 h128 h178 h278 (Or.inr rfl)
          · intro h012
            have h124 : (e 1 2 4 : ℕ) = 0 := zero_of_not_one (fun h124 => reject law 0 1 2 4 h012 h014 h024 h124 (Or.inr rfl))
            have h126 : (e 1 2 6 : ℕ) = 1 := one_of_not_zero (fun h126 => reject law 0 1 2 6 h012 h016 h026 h126 (Or.inl rfl))
            have h127 : (e 1 2 7 : ℕ) = 1 := one_of_not_zero (fun h127 => reject law 1 2 4 7 h124 h127 h147 h247 (Or.inl rfl))
            exact reject law 1 2 6 7 h126 h127 h167 h267 (Or.inr rfl)
    · intro h016
      have h017 : (e 0 1 7 : ℕ) = 0 := zero_of_not_one (fun h017 => reject law 0 1 6 7 h016 h017 h067 h167 (Or.inr rfl))
      have h018 : (e 0 1 8 : ℕ) = 1 := one_of_not_zero (fun h018 => reject law 0 1 7 8 h017 h018 h078 h178 (Or.inl rfl))
      apply split_face (e 0 2 4)
      · intro h024
        have h026 : (e 0 2 6 : ℕ) = 1 := one_of_not_zero (fun h026 => reject law 0 2 4 6 h024 h026 h046 h246 (Or.inl rfl))
        have h028 : (e 0 2 8 : ℕ) = 1 := one_of_not_zero (fun h028 => reject law 0 2 4 8 h024 h028 h048 h248 (Or.inl rfl))
        exact reject law 0 2 6 8 h026 h028 h068 h268 (Or.inr rfl)
      · intro h024
        have h027 : (e 0 2 7 : ℕ) = 0 := zero_of_not_one (fun h027 => reject law 0 2 4 7 h024 h027 h047 h247 (Or.inr rfl))
        have h028 : (e 0 2 8 : ℕ) = 1 := one_of_not_zero (fun h028 => reject law 0 2 7 8 h027 h028 h078 h278 (Or.inl rfl))
        have h026 : (e 0 2 6 : ℕ) = 0 := zero_of_not_one (fun h026 => reject law 0 2 6 8 h026 h028 h068 h268 (Or.inr rfl))
        apply split_face (e 0 1 2)
        · intro h012
          have h126 : (e 1 2 6 : ℕ) = 1 := one_of_not_zero (fun h126 => reject law 0 1 2 6 h012 h016 h026 h126 (Or.inl rfl))
          have h127 : (e 1 2 7 : ℕ) = 0 := zero_of_not_one (fun h127 => reject law 0 1 2 7 h012 h017 h027 h127 (Or.inl rfl))
          have h124 : (e 1 2 4 : ℕ) = 0 := zero_of_not_one (fun h124 => reject law 1 2 4 6 h124 h126 h146 h246 (Or.inr rfl))
          exact reject law 1 2 4 7 h124 h127 h147 h247 (Or.inl rfl)
        · intro h012
          have h127 : (e 1 2 7 : ℕ) = 1 := one_of_not_zero (fun h127 => reject law 0 1 2 7 h012 h017 h027 h127 (Or.inl rfl))
          have h128 : (e 1 2 8 : ℕ) = 0 := zero_of_not_one (fun h128 => reject law 0 1 2 8 h012 h018 h028 h128 (Or.inr rfl))
          have h126 : (e 1 2 6 : ℕ) = 0 := zero_of_not_one (fun h126 => reject law 1 2 6 7 h126 h127 h167 h267 (Or.inr rfl))
          exact reject law 1 2 6 8 h126 h128 h168 h268 (Or.inl rfl)

theorem excluded_7 (H : Graph) (law : W390LinkVC.CleanLaw (W390FaceLaw.bit H))
    (_fixed : HeavyFixed H)
    (r0 : rowMask (W390FaceLaw.bit H) 0 = 492)
    (r1 : rowMask (W390FaceLaw.bit H) 1 = 658)
    (r2 : rowMask (W390FaceLaw.bit H) 2 = 950)
    (r3 : rowMask (W390FaceLaw.bit H) 3 = 121) : False := by
  let e : Signal := W390FaceLaw.bit H
  have h045 : (e 0 4 5 : ℕ) = 0 := extract_bit e 0 0 r0
  have h046 : (e 0 4 6 : ℕ) = 0 := extract_bit e 0 1 r0
  have h047 : (e 0 4 7 : ℕ) = 1 := extract_bit e 0 2 r0
  have h048 : (e 0 4 8 : ℕ) = 1 := extract_bit e 0 3 r0
  have h057 : (e 0 5 7 : ℕ) = 1 := extract_bit e 0 5 r0
  have h067 : (e 0 6 7 : ℕ) = 1 := extract_bit e 0 7 r0
  have h068 : (e 0 6 8 : ℕ) = 1 := extract_bit e 0 8 r0
  have h078 : (e 0 7 8 : ℕ) = 0 := extract_bit e 0 9 r0
  have h145 : (e 1 4 5 : ℕ) = 0 := extract_bit e 1 0 r1
  have h146 : (e 1 4 6 : ℕ) = 1 := extract_bit e 1 1 r1
  have h147 : (e 1 4 7 : ℕ) = 0 := extract_bit e 1 2 r1
  have h156 : (e 1 5 6 : ℕ) = 1 := extract_bit e 1 4 r1
  have h157 : (e 1 5 7 : ℕ) = 0 := extract_bit e 1 5 r1
  have h167 : (e 1 6 7 : ℕ) = 1 := extract_bit e 1 7 r1
  have h168 : (e 1 6 8 : ℕ) = 0 := extract_bit e 1 8 r1
  have h178 : (e 1 7 8 : ℕ) = 1 := extract_bit e 1 9 r1
  have h246 : (e 2 4 6 : ℕ) = 1 := extract_bit e 2 1 r2
  have h247 : (e 2 4 7 : ℕ) = 1 := extract_bit e 2 2 r2
  have h248 : (e 2 4 8 : ℕ) = 0 := extract_bit e 2 3 r2
  have h267 : (e 2 6 7 : ℕ) = 1 := extract_bit e 2 7 r2
  have h268 : (e 2 6 8 : ℕ) = 1 := extract_bit e 2 8 r2
  have h278 : (e 2 7 8 : ℕ) = 1 := extract_bit e 2 9 r2
  have h345 : (e 3 4 5 : ℕ) = 1 := extract_bit e 3 0 r3
  have h346 : (e 3 4 6 : ℕ) = 0 := extract_bit e 3 1 r3
  have h347 : (e 3 4 7 : ℕ) = 0 := extract_bit e 3 2 r3
  have h348 : (e 3 4 8 : ℕ) = 1 := extract_bit e 3 3 r3
  have h356 : (e 3 5 6 : ℕ) = 1 := extract_bit e 3 4 r3
  have h357 : (e 3 5 7 : ℕ) = 1 := extract_bit e 3 5 r3
  have h378 : (e 3 7 8 : ℕ) = 0 := extract_bit e 3 9 r3
  apply split_face (e 0 1 4)
  · intro h014
    have h016 : (e 0 1 6 : ℕ) = 1 := one_of_not_zero (fun h016 => reject law 0 1 4 6 h014 h016 h046 h146 (Or.inl rfl))
    have h017 : (e 0 1 7 : ℕ) = 1 := one_of_not_zero (fun h017 => reject law 0 1 4 7 h014 h017 h047 h147 (Or.inl rfl))
    exact reject law 0 1 6 7 h016 h017 h067 h167 (Or.inr rfl)
  · intro h014
    have h015 : (e 0 1 5 : ℕ) = 1 := one_of_not_zero (fun h015 => reject law 0 1 4 5 h014 h015 h045 h145 (Or.inl rfl))
    apply split_face (e 0 1 6)
    · intro h016
      apply split_face (e 0 1 7)
      · intro h017
        apply split_face (e 0 3 4)
        · intro h034
          have h035 : (e 0 3 5 : ℕ) = 1 := one_of_not_zero (fun h035 => reject law 0 3 4 5 h034 h035 h045 h345 (Or.inl rfl))
          have h037 : (e 0 3 7 : ℕ) = 1 := one_of_not_zero (fun h037 => reject law 0 3 4 7 h034 h037 h047 h347 (Or.inl rfl))
          exact reject law 0 3 5 7 h035 h037 h057 h357 (Or.inr rfl)
        · intro h034
          have h036 : (e 0 3 6 : ℕ) = 1 := one_of_not_zero (fun h036 => reject law 0 3 4 6 h034 h036 h046 h346 (Or.inl rfl))
          have h038 : (e 0 3 8 : ℕ) = 0 := zero_of_not_one (fun h038 => reject law 0 3 4 8 h034 h038 h048 h348 (Or.inr rfl))
          have h037 : (e 0 3 7 : ℕ) = 0 := zero_of_not_one (fun h037 => reject law 0 3 7 8 h037 h038 h078 h378 (Or.inl rfl))
          apply split_face (e 0 3 5)
          · intro h035
            apply split_face (e 0 1 3)
            · intro h013
              have h135 : (e 1 3 5 : ℕ) = 1 := one_of_not_zero (fun h135 => reject law 0 1 3 5 h013 h015 h035 h135 (Or.inl rfl))
              have h136 : (e 1 3 6 : ℕ) = 1 := one_of_not_zero (fun h136 => reject law 0 1 3 6 h013 h016 h036 h136 (Or.inl rfl))
              exact reject law 1 3 5 6 h135 h136 h156 h356 (Or.inr rfl)
            · intro h013
              have h134 : (e 1 3 4 : ℕ) = 0 := zero_of_not_one (fun h134 => reject law 0 1 3 4 h013 h014 h034 h134 (Or.inr rfl))
              have h137 : (e 1 3 7 : ℕ) = 1 := one_of_not_zero (fun h137 => reject law 0 1 3 7 h013 h017 h037 h137 (Or.inl rfl))
              exact reject law 1 3 4 7 h134 h137 h147 h347 (Or.inl rfl)
          · intro h035
            apply split_face (e 0 1 3)
            · intro h013
              have h136 : (e 1 3 6 : ℕ) = 1 := one_of_not_zero (fun h136 => reject law 0 1 3 6 h013 h016 h036 h136 (Or.inl rfl))
              have h137 : (e 1 3 7 : ℕ) = 0 := zero_of_not_one (fun h137 => reject law 0 1 3 7 h013 h017 h037 h137 (Or.inl rfl))
              have h135 : (e 1 3 5 : ℕ) = 0 := zero_of_not_one (fun h135 => reject law 1 3 5 6 h135 h136 h156 h356 (Or.inr rfl))
              exact reject law 1 3 5 7 h135 h137 h157 h357 (Or.inl rfl)
            · intro h013
              have h134 : (e 1 3 4 : ℕ) = 0 := zero_of_not_one (fun h134 => reject law 0 1 3 4 h013 h014 h034 h134 (Or.inr rfl))
              have h135 : (e 1 3 5 : ℕ) = 0 := zero_of_not_one (fun h135 => reject law 0 1 3 5 h013 h015 h035 h135 (Or.inr rfl))
              exact reject law 1 3 4 5 h134 h135 h145 h345 (Or.inl rfl)
      · intro h017
        apply split_face (e 0 2 4)
        · intro h024
          have h026 : (e 0 2 6 : ℕ) = 1 := one_of_not_zero (fun h026 => reject law 0 2 4 6 h024 h026 h046 h246 (Or.inl rfl))
          have h028 : (e 0 2 8 : ℕ) = 1 := one_of_not_zero (fun h028 => reject law 0 2 4 8 h024 h028 h048 h248 (Or.inl rfl))
          exact reject law 0 2 6 8 h026 h028 h068 h268 (Or.inr rfl)
        · intro h024
          have h027 : (e 0 2 7 : ℕ) = 0 := zero_of_not_one (fun h027 => reject law 0 2 4 7 h024 h027 h047 h247 (Or.inr rfl))
          have h028 : (e 0 2 8 : ℕ) = 1 := one_of_not_zero (fun h028 => reject law 0 2 7 8 h027 h028 h078 h278 (Or.inl rfl))
          have h026 : (e 0 2 6 : ℕ) = 0 := zero_of_not_one (fun h026 => reject law 0 2 6 8 h026 h028 h068 h268 (Or.inr rfl))
          apply split_face (e 0 1 2)
          · intro h012
            have h126 : (e 1 2 6 : ℕ) = 0 := zero_of_not_one (fun h126 => reject law 0 1 2 6 h012 h016 h026 h126 (Or.inl rfl))
            have h127 : (e 1 2 7 : ℕ) = 1 := one_of_not_zero (fun h127 => reject law 0 1 2 7 h012 h017 h027 h127 (Or.inl rfl))
            have h128 : (e 1 2 8 : ℕ) = 1 := one_of_not_zero (fun h128 => reject law 1 2 6 8 h126 h128 h168 h268 (Or.inl rfl))
            exact reject law 1 2 7 8 h127 h128 h178 h278 (Or.inr rfl)
          · intro h012
            have h124 : (e 1 2 4 : ℕ) = 0 := zero_of_not_one (fun h124 => reject law 0 1 2 4 h012 h014 h024 h124 (Or.inr rfl))
            have h126 : (e 1 2 6 : ℕ) = 1 := one_of_not_zero (fun h126 => reject law 0 1 2 6 h012 h016 h026 h126 (Or.inl rfl))
            have h127 : (e 1 2 7 : ℕ) = 1 := one_of_not_zero (fun h127 => reject law 1 2 4 7 h124 h127 h147 h247 (Or.inl rfl))
            exact reject law 1 2 6 7 h126 h127 h167 h267 (Or.inr rfl)
    · intro h016
      have h017 : (e 0 1 7 : ℕ) = 0 := zero_of_not_one (fun h017 => reject law 0 1 6 7 h016 h017 h067 h167 (Or.inr rfl))
      have h018 : (e 0 1 8 : ℕ) = 1 := one_of_not_zero (fun h018 => reject law 0 1 7 8 h017 h018 h078 h178 (Or.inl rfl))
      apply split_face (e 0 2 4)
      · intro h024
        have h026 : (e 0 2 6 : ℕ) = 1 := one_of_not_zero (fun h026 => reject law 0 2 4 6 h024 h026 h046 h246 (Or.inl rfl))
        have h028 : (e 0 2 8 : ℕ) = 1 := one_of_not_zero (fun h028 => reject law 0 2 4 8 h024 h028 h048 h248 (Or.inl rfl))
        exact reject law 0 2 6 8 h026 h028 h068 h268 (Or.inr rfl)
      · intro h024
        have h027 : (e 0 2 7 : ℕ) = 0 := zero_of_not_one (fun h027 => reject law 0 2 4 7 h024 h027 h047 h247 (Or.inr rfl))
        have h028 : (e 0 2 8 : ℕ) = 1 := one_of_not_zero (fun h028 => reject law 0 2 7 8 h027 h028 h078 h278 (Or.inl rfl))
        have h026 : (e 0 2 6 : ℕ) = 0 := zero_of_not_one (fun h026 => reject law 0 2 6 8 h026 h028 h068 h268 (Or.inr rfl))
        apply split_face (e 0 1 2)
        · intro h012
          have h126 : (e 1 2 6 : ℕ) = 1 := one_of_not_zero (fun h126 => reject law 0 1 2 6 h012 h016 h026 h126 (Or.inl rfl))
          have h127 : (e 1 2 7 : ℕ) = 0 := zero_of_not_one (fun h127 => reject law 0 1 2 7 h012 h017 h027 h127 (Or.inl rfl))
          have h124 : (e 1 2 4 : ℕ) = 0 := zero_of_not_one (fun h124 => reject law 1 2 4 6 h124 h126 h146 h246 (Or.inr rfl))
          exact reject law 1 2 4 7 h124 h127 h147 h247 (Or.inl rfl)
        · intro h012
          have h127 : (e 1 2 7 : ℕ) = 1 := one_of_not_zero (fun h127 => reject law 0 1 2 7 h012 h017 h027 h127 (Or.inl rfl))
          have h128 : (e 1 2 8 : ℕ) = 0 := zero_of_not_one (fun h128 => reject law 0 1 2 8 h012 h018 h028 h128 (Or.inr rfl))
          have h126 : (e 1 2 6 : ℕ) = 0 := zero_of_not_one (fun h126 => reject law 1 2 6 7 h126 h127 h167 h267 (Or.inr rfl))
          exact reject law 1 2 6 8 h126 h128 h168 h268 (Or.inl rfl)

theorem excluded_8 (H : Graph) (law : W390LinkVC.CleanLaw (W390FaceLaw.bit H))
    (_fixed : HeavyFixed H)
    (r0 : rowMask (W390FaceLaw.bit H) 0 = 492)
    (r1 : rowMask (W390FaceLaw.bit H) 1 = 694)
    (r2 : rowMask (W390FaceLaw.bit H) 2 = 914)
    (r3 : rowMask (W390FaceLaw.bit H) 3 = 57) : False := by
  let e : Signal := W390FaceLaw.bit H
  have h045 : (e 0 4 5 : ℕ) = 0 := extract_bit e 0 0 r0
  have h046 : (e 0 4 6 : ℕ) = 0 := extract_bit e 0 1 r0
  have h047 : (e 0 4 7 : ℕ) = 1 := extract_bit e 0 2 r0
  have h048 : (e 0 4 8 : ℕ) = 1 := extract_bit e 0 3 r0
  have h057 : (e 0 5 7 : ℕ) = 1 := extract_bit e 0 5 r0
  have h058 : (e 0 5 8 : ℕ) = 1 := extract_bit e 0 6 r0
  have h067 : (e 0 6 7 : ℕ) = 1 := extract_bit e 0 7 r0
  have h068 : (e 0 6 8 : ℕ) = 1 := extract_bit e 0 8 r0
  have h078 : (e 0 7 8 : ℕ) = 0 := extract_bit e 0 9 r0
  have h145 : (e 1 4 5 : ℕ) = 0 := extract_bit e 1 0 r1
  have h146 : (e 1 4 6 : ℕ) = 1 := extract_bit e 1 1 r1
  have h147 : (e 1 4 7 : ℕ) = 1 := extract_bit e 1 2 r1
  have h148 : (e 1 4 8 : ℕ) = 0 := extract_bit e 1 3 r1
  have h156 : (e 1 5 6 : ℕ) = 1 := extract_bit e 1 4 r1
  have h157 : (e 1 5 7 : ℕ) = 1 := extract_bit e 1 5 r1
  have h158 : (e 1 5 8 : ℕ) = 0 := extract_bit e 1 6 r1
  have h167 : (e 1 6 7 : ℕ) = 1 := extract_bit e 1 7 r1
  have h168 : (e 1 6 8 : ℕ) = 0 := extract_bit e 1 8 r1
  have h178 : (e 1 7 8 : ℕ) = 1 := extract_bit e 1 9 r1
  have h245 : (e 2 4 5 : ℕ) = 0 := extract_bit e 2 0 r2
  have h246 : (e 2 4 6 : ℕ) = 1 := extract_bit e 2 1 r2
  have h247 : (e 2 4 7 : ℕ) = 0 := extract_bit e 2 2 r2
  have h248 : (e 2 4 8 : ℕ) = 0 := extract_bit e 2 3 r2
  have h267 : (e 2 6 7 : ℕ) = 1 := extract_bit e 2 7 r2
  have h268 : (e 2 6 8 : ℕ) = 1 := extract_bit e 2 8 r2
  have h278 : (e 2 7 8 : ℕ) = 1 := extract_bit e 2 9 r2
  have h345 : (e 3 4 5 : ℕ) = 1 := extract_bit e 3 0 r3
  have h346 : (e 3 4 6 : ℕ) = 0 := extract_bit e 3 1 r3
  have h347 : (e 3 4 7 : ℕ) = 0 := extract_bit e 3 2 r3
  have h348 : (e 3 4 8 : ℕ) = 1 := extract_bit e 3 3 r3
  have h356 : (e 3 5 6 : ℕ) = 1 := extract_bit e 3 4 r3
  have h357 : (e 3 5 7 : ℕ) = 1 := extract_bit e 3 5 r3
  have h358 : (e 3 5 8 : ℕ) = 0 := extract_bit e 3 6 r3
  have h367 : (e 3 6 7 : ℕ) = 0 := extract_bit e 3 7 r3
  have h378 : (e 3 7 8 : ℕ) = 0 := extract_bit e 3 9 r3
  apply split_face (e 0 1 4)
  · intro h014
    have h015 : (e 0 1 5 : ℕ) = 0 := zero_of_not_one (fun h015 => reject law 0 1 4 5 h014 h015 h045 h145 (Or.inl rfl))
    have h016 : (e 0 1 6 : ℕ) = 1 := one_of_not_zero (fun h016 => reject law 0 1 4 6 h014 h016 h046 h146 (Or.inl rfl))
    have h018 : (e 0 1 8 : ℕ) = 1 := one_of_not_zero (fun h018 => reject law 0 1 4 8 h014 h018 h048 h148 (Or.inl rfl))
    have h017 : (e 0 1 7 : ℕ) = 0 := zero_of_not_one (fun h017 => reject law 0 1 6 7 h016 h017 h067 h167 (Or.inr rfl))
    apply split_face (e 0 2 4)
    · intro h024
      have h026 : (e 0 2 6 : ℕ) = 1 := one_of_not_zero (fun h026 => reject law 0 2 4 6 h024 h026 h046 h246 (Or.inl rfl))
      have h027 : (e 0 2 7 : ℕ) = 1 := one_of_not_zero (fun h027 => reject law 0 2 4 7 h024 h027 h047 h247 (Or.inl rfl))
      exact reject law 0 2 6 7 h026 h027 h067 h267 (Or.inr rfl)
    · intro h024
      have h025 : (e 0 2 5 : ℕ) = 1 := one_of_not_zero (fun h025 => reject law 0 2 4 5 h024 h025 h045 h245 (Or.inl rfl))
      apply split_face (e 0 2 6)
      · intro h026
        apply split_face (e 0 2 7)
        · intro h027
          have h028 : (e 0 2 8 : ℕ) = 1 := one_of_not_zero (fun h028 => reject law 0 2 7 8 h027 h028 h078 h278 (Or.inl rfl))
          apply split_face (e 0 1 2)
          · intro h012
            have h124 : (e 1 2 4 : ℕ) = 1 := one_of_not_zero (fun h124 => reject law 0 1 2 4 h012 h014 h024 h124 (Or.inl rfl))
            have h126 : (e 1 2 6 : ℕ) = 1 := one_of_not_zero (fun h126 => reject law 0 1 2 6 h012 h016 h026 h126 (Or.inl rfl))
            exact reject law 1 2 4 6 h124 h126 h146 h246 (Or.inr rfl)
          · intro h012
            have h127 : (e 1 2 7 : ℕ) = 1 := one_of_not_zero (fun h127 => reject law 0 1 2 7 h012 h017 h027 h127 (Or.inl rfl))
            have h128 : (e 1 2 8 : ℕ) = 0 := zero_of_not_one (fun h128 => reject law 0 1 2 8 h012 h018 h028 h128 (Or.inr rfl))
            have h126 : (e 1 2 6 : ℕ) = 0 := zero_of_not_one (fun h126 => reject law 1 2 6 7 h126 h127 h167 h267 (Or.inr rfl))
            exact reject law 1 2 6 8 h126 h128 h168 h268 (Or.inl rfl)
        · intro h027
          apply split_face (e 0 1 2)
          · intro h012
            have h124 : (e 1 2 4 : ℕ) = 1 := one_of_not_zero (fun h124 => reject law 0 1 2 4 h012 h014 h024 h124 (Or.inl rfl))
            have h126 : (e 1 2 6 : ℕ) = 1 := one_of_not_zero (fun h126 => reject law 0 1 2 6 h012 h016 h026 h126 (Or.inl rfl))
            exact reject law 1 2 4 6 h124 h126 h146 h246 (Or.inr rfl)
          · intro h012
            apply split_face (e 1 2 4)
            · intro h124
              have h127 : (e 1 2 7 : ℕ) = 1 := one_of_not_zero (fun h127 => reject law 1 2 4 7 h124 h127 h147 h247 (Or.inl rfl))
              have h128 : (e 1 2 8 : ℕ) = 0 := zero_of_not_one (fun h128 => reject law 1 2 4 8 h124 h128 h148 h248 (Or.inl rfl))
              have h126 : (e 1 2 6 : ℕ) = 0 := zero_of_not_one (fun h126 => reject law 1 2 6 7 h126 h127 h167 h267 (Or.inr rfl))
              exact reject law 1 2 6 8 h126 h128 h168 h268 (Or.inl rfl)
            · intro h124
              have h125 : (e 1 2 5 : ℕ) = 1 := one_of_not_zero (fun h125 => reject law 1 2 4 5 h124 h125 h145 h245 (Or.inl rfl))
              have h126 : (e 1 2 6 : ℕ) = 0 := zero_of_not_one (fun h126 => reject law 1 2 4 6 h124 h126 h146 h246 (Or.inr rfl))
              apply split_face (e 0 3 4)
              · intro h034
                have h035 : (e 0 3 5 : ℕ) = 1 := one_of_not_zero (fun h035 => reject law 0 3 4 5 h034 h035 h045 h345 (Or.inl rfl))
                have h037 : (e 0 3 7 : ℕ) = 1 := one_of_not_zero (fun h037 => reject law 0 3 4 7 h034 h037 h047 h347 (Or.inl rfl))
                exact reject law 0 3 5 7 h035 h037 h057 h357 (Or.inr rfl)
              · intro h034
                have h036 : (e 0 3 6 : ℕ) = 1 := one_of_not_zero (fun h036 => reject law 0 3 4 6 h034 h036 h046 h346 (Or.inl rfl))
                have h038 : (e 0 3 8 : ℕ) = 0 := zero_of_not_one (fun h038 => reject law 0 3 4 8 h034 h038 h048 h348 (Or.inr rfl))
                have h035 : (e 0 3 5 : ℕ) = 1 := one_of_not_zero (fun h035 => reject law 0 3 5 8 h035 h038 h058 h358 (Or.inl rfl))
                have h037 : (e 0 3 7 : ℕ) = 0 := zero_of_not_one (fun h037 => reject law 0 3 7 8 h037 h038 h078 h378 (Or.inl rfl))
                apply split_face (e 0 1 3)
                · intro h013
                  have h135 : (e 1 3 5 : ℕ) = 1 := one_of_not_zero (fun h135 => reject law 0 1 3 5 h013 h015 h035 h135 (Or.inl rfl))
                  have h137 : (e 1 3 7 : ℕ) = 0 := zero_of_not_one (fun h137 => reject law 0 1 3 7 h013 h017 h037 h137 (Or.inl rfl))
                  have h136 : (e 1 3 6 : ℕ) = 0 := zero_of_not_one (fun h136 => reject law 1 3 5 6 h135 h136 h156 h356 (Or.inr rfl))
                  exact reject law 1 3 6 7 h136 h137 h167 h367 (Or.inl rfl)
                · intro h013
                  have h136 : (e 1 3 6 : ℕ) = 0 := zero_of_not_one (fun h136 => reject law 0 1 3 6 h013 h016 h036 h136 (Or.inr rfl))
                  have h137 : (e 1 3 7 : ℕ) = 1 := one_of_not_zero (fun h137 => reject law 0 1 3 7 h013 h017 h037 h137 (Or.inl rfl))
                  have h134 : (e 1 3 4 : ℕ) = 1 := one_of_not_zero (fun h134 => reject law 1 3 4 6 h134 h136 h146 h346 (Or.inl rfl))
                  have h135 : (e 1 3 5 : ℕ) = 0 := zero_of_not_one (fun h135 => reject law 1 3 5 7 h135 h137 h157 h357 (Or.inr rfl))
                  apply split_face (e 0 2 3)
                  · intro h023
                    have h236 : (e 2 3 6 : ℕ) = 1 := one_of_not_zero (fun h236 => reject law 0 2 3 6 h023 h026 h036 h236 (Or.inl rfl))
                    have h237 : (e 2 3 7 : ℕ) = 1 := one_of_not_zero (fun h237 => reject law 0 2 3 7 h023 h027 h037 h237 (Or.inl rfl))
                    have h123 : (e 1 2 3 : ℕ) = 1 := one_of_not_zero (fun h123 => reject law 1 2 3 6 h123 h126 h136 h236 (Or.inl rfl))
                    have h234 : (e 2 3 4 : ℕ) = 1 := one_of_not_zero (fun h234 => reject law 2 3 4 7 h234 h237 h247 h347 (Or.inl rfl))
                    exact reject law 1 2 3 4 h123 h124 h134 h234 (Or.inr rfl)
                  · intro h023
                    have h123 : (e 1 2 3 : ℕ) = 0 := zero_of_not_one (fun h123 => reject law 0 1 2 3 h012 h013 h023 h123 (Or.inr rfl))
                    have h235 : (e 2 3 5 : ℕ) = 0 := zero_of_not_one (fun h235 => reject law 0 2 3 5 h023 h025 h035 h235 (Or.inr rfl))
                    exact reject law 1 2 3 5 h123 h125 h135 h235 (Or.inl rfl)
      · intro h026
        have h027 : (e 0 2 7 : ℕ) = 0 := zero_of_not_one (fun h027 => reject law 0 2 6 7 h026 h027 h067 h267 (Or.inr rfl))
        have h028 : (e 0 2 8 : ℕ) = 0 := zero_of_not_one (fun h028 => reject law 0 2 6 8 h026 h028 h068 h268 (Or.inr rfl))
        exact reject law 0 2 7 8 h027 h028 h078 h278 (Or.inl rfl)
  · intro h014
    have h015 : (e 0 1 5 : ℕ) = 1 := one_of_not_zero (fun h015 => reject law 0 1 4 5 h014 h015 h045 h145 (Or.inl rfl))
    have h017 : (e 0 1 7 : ℕ) = 0 := zero_of_not_one (fun h017 => reject law 0 1 4 7 h014 h017 h047 h147 (Or.inr rfl))
    have h018 : (e 0 1 8 : ℕ) = 1 := one_of_not_zero (fun h018 => reject law 0 1 7 8 h017 h018 h078 h178 (Or.inl rfl))
    apply split_face (e 0 1 6)
    · intro h016
      apply split_face (e 0 3 4)
      · intro h034
        have h035 : (e 0 3 5 : ℕ) = 1 := one_of_not_zero (fun h035 => reject law 0 3 4 5 h034 h035 h045 h345 (Or.inl rfl))
        have h037 : (e 0 3 7 : ℕ) = 1 := one_of_not_zero (fun h037 => reject law 0 3 4 7 h034 h037 h047 h347 (Or.inl rfl))
        exact reject law 0 3 5 7 h035 h037 h057 h357 (Or.inr rfl)
      · intro h034
        have h036 : (e 0 3 6 : ℕ) = 1 := one_of_not_zero (fun h036 => reject law 0 3 4 6 h034 h036 h046 h346 (Or.inl rfl))
        have h038 : (e 0 3 8 : ℕ) = 0 := zero_of_not_one (fun h038 => reject law 0 3 4 8 h034 h038 h048 h348 (Or.inr rfl))
        have h035 : (e 0 3 5 : ℕ) = 1 := one_of_not_zero (fun h035 => reject law 0 3 5 8 h035 h038 h058 h358 (Or.inl rfl))
        apply split_face (e 0 1 3)
        · intro h013
          have h136 : (e 1 3 6 : ℕ) = 1 := one_of_not_zero (fun h136 => reject law 0 1 3 6 h013 h016 h036 h136 (Or.inl rfl))
          have h138 : (e 1 3 8 : ℕ) = 1 := one_of_not_zero (fun h138 => reject law 0 1 3 8 h013 h018 h038 h138 (Or.inl rfl))
          have h135 : (e 1 3 5 : ℕ) = 0 := zero_of_not_one (fun h135 => reject law 1 3 5 6 h135 h136 h156 h356 (Or.inr rfl))
          exact reject law 1 3 5 8 h135 h138 h158 h358 (Or.inl rfl)
        · intro h013
          have h134 : (e 1 3 4 : ℕ) = 0 := zero_of_not_one (fun h134 => reject law 0 1 3 4 h013 h014 h034 h134 (Or.inr rfl))
          have h135 : (e 1 3 5 : ℕ) = 0 := zero_of_not_one (fun h135 => reject law 0 1 3 5 h013 h015 h035 h135 (Or.inr rfl))
          exact reject law 1 3 4 5 h134 h135 h145 h345 (Or.inl rfl)
    · intro h016
      apply split_face (e 0 2 4)
      · intro h024
        have h026 : (e 0 2 6 : ℕ) = 1 := one_of_not_zero (fun h026 => reject law 0 2 4 6 h024 h026 h046 h246 (Or.inl rfl))
        have h027 : (e 0 2 7 : ℕ) = 1 := one_of_not_zero (fun h027 => reject law 0 2 4 7 h024 h027 h047 h247 (Or.inl rfl))
        exact reject law 0 2 6 7 h026 h027 h067 h267 (Or.inr rfl)
      · intro h024
        apply split_face (e 0 2 6)
        · intro h026
          apply split_face (e 0 2 7)
          · intro h027
            have h028 : (e 0 2 8 : ℕ) = 1 := one_of_not_zero (fun h028 => reject law 0 2 7 8 h027 h028 h078 h278 (Or.inl rfl))
            apply split_face (e 0 1 2)
            · intro h012
              have h126 : (e 1 2 6 : ℕ) = 1 := one_of_not_zero (fun h126 => reject law 0 1 2 6 h012 h016 h026 h126 (Or.inl rfl))
              have h127 : (e 1 2 7 : ℕ) = 0 := zero_of_not_one (fun h127 => reject law 0 1 2 7 h012 h017 h027 h127 (Or.inl rfl))
              have h124 : (e 1 2 4 : ℕ) = 0 := zero_of_not_one (fun h124 => reject law 1 2 4 6 h124 h126 h146 h246 (Or.inr rfl))
              exact reject law 1 2 4 7 h124 h127 h147 h247 (Or.inl rfl)
            · intro h012
              have h127 : (e 1 2 7 : ℕ) = 1 := one_of_not_zero (fun h127 => reject law 0 1 2 7 h012 h017 h027 h127 (Or.inl rfl))
              have h128 : (e 1 2 8 : ℕ) = 0 := zero_of_not_one (fun h128 => reject law 0 1 2 8 h012 h018 h028 h128 (Or.inr rfl))
              have h126 : (e 1 2 6 : ℕ) = 0 := zero_of_not_one (fun h126 => reject law 1 2 6 7 h126 h127 h167 h267 (Or.inr rfl))
              exact reject law 1 2 6 8 h126 h128 h168 h268 (Or.inl rfl)
          · intro h027
            apply split_face (e 0 2 8)
            · intro h028
              apply split_face (e 0 1 2)
              · intro h012
                have h126 : (e 1 2 6 : ℕ) = 1 := one_of_not_zero (fun h126 => reject law 0 1 2 6 h012 h016 h026 h126 (Or.inl rfl))
                have h128 : (e 1 2 8 : ℕ) = 1 := one_of_not_zero (fun h128 => reject law 0 1 2 8 h012 h018 h028 h128 (Or.inl rfl))
                have h124 : (e 1 2 4 : ℕ) = 0 := zero_of_not_one (fun h124 => reject law 1 2 4 6 h124 h126 h146 h246 (Or.inr rfl))
                exact reject law 1 2 4 8 h124 h128 h148 h248 (Or.inl rfl)
              · intro h012
                have h124 : (e 1 2 4 : ℕ) = 0 := zero_of_not_one (fun h124 => reject law 0 1 2 4 h012 h014 h024 h124 (Or.inr rfl))
                have h127 : (e 1 2 7 : ℕ) = 1 := one_of_not_zero (fun h127 => reject law 1 2 4 7 h124 h127 h147 h247 (Or.inl rfl))
                have h128 : (e 1 2 8 : ℕ) = 0 := zero_of_not_one (fun h128 => reject law 1 2 4 8 h124 h128 h148 h248 (Or.inl rfl))
                have h126 : (e 1 2 6 : ℕ) = 0 := zero_of_not_one (fun h126 => reject law 1 2 6 7 h126 h127 h167 h267 (Or.inr rfl))
                exact reject law 1 2 6 8 h126 h128 h168 h268 (Or.inl rfl)
            · intro h028
              apply split_face (e 0 1 2)
              · intro h012
                have h126 : (e 1 2 6 : ℕ) = 1 := one_of_not_zero (fun h126 => reject law 0 1 2 6 h012 h016 h026 h126 (Or.inl rfl))
                have h127 : (e 1 2 7 : ℕ) = 1 := one_of_not_zero (fun h127 => reject law 0 1 2 7 h012 h017 h027 h127 (Or.inl rfl))
                exact reject law 1 2 6 7 h126 h127 h167 h267 (Or.inr rfl)
              · intro h012
                have h124 : (e 1 2 4 : ℕ) = 0 := zero_of_not_one (fun h124 => reject law 0 1 2 4 h012 h014 h024 h124 (Or.inr rfl))
                have h128 : (e 1 2 8 : ℕ) = 0 := zero_of_not_one (fun h128 => reject law 0 1 2 8 h012 h018 h028 h128 (Or.inr rfl))
                have h127 : (e 1 2 7 : ℕ) = 1 := one_of_not_zero (fun h127 => reject law 1 2 4 7 h124 h127 h147 h247 (Or.inl rfl))
                have h126 : (e 1 2 6 : ℕ) = 0 := zero_of_not_one (fun h126 => reject law 1 2 6 7 h126 h127 h167 h267 (Or.inr rfl))
                exact reject law 1 2 6 8 h126 h128 h168 h268 (Or.inl rfl)
        · intro h026
          have h027 : (e 0 2 7 : ℕ) = 0 := zero_of_not_one (fun h027 => reject law 0 2 6 7 h026 h027 h067 h267 (Or.inr rfl))
          have h028 : (e 0 2 8 : ℕ) = 0 := zero_of_not_one (fun h028 => reject law 0 2 6 8 h026 h028 h068 h268 (Or.inr rfl))
          exact reject law 0 2 7 8 h027 h028 h078 h278 (Or.inl rfl)

theorem excluded_9 (H : Graph) (law : W390LinkVC.CleanLaw (W390FaceLaw.bit H))
    (_fixed : HeavyFixed H)
    (r0 : rowMask (W390FaceLaw.bit H) 0 = 492)
    (r1 : rowMask (W390FaceLaw.bit H) 1 = 694)
    (r2 : rowMask (W390FaceLaw.bit H) 2 = 914)
    (r3 : rowMask (W390FaceLaw.bit H) 3 = 121) : False := by
  let e : Signal := W390FaceLaw.bit H
  have h045 : (e 0 4 5 : ℕ) = 0 := extract_bit e 0 0 r0
  have h046 : (e 0 4 6 : ℕ) = 0 := extract_bit e 0 1 r0
  have h047 : (e 0 4 7 : ℕ) = 1 := extract_bit e 0 2 r0
  have h048 : (e 0 4 8 : ℕ) = 1 := extract_bit e 0 3 r0
  have h057 : (e 0 5 7 : ℕ) = 1 := extract_bit e 0 5 r0
  have h067 : (e 0 6 7 : ℕ) = 1 := extract_bit e 0 7 r0
  have h068 : (e 0 6 8 : ℕ) = 1 := extract_bit e 0 8 r0
  have h078 : (e 0 7 8 : ℕ) = 0 := extract_bit e 0 9 r0
  have h145 : (e 1 4 5 : ℕ) = 0 := extract_bit e 1 0 r1
  have h146 : (e 1 4 6 : ℕ) = 1 := extract_bit e 1 1 r1
  have h147 : (e 1 4 7 : ℕ) = 1 := extract_bit e 1 2 r1
  have h148 : (e 1 4 8 : ℕ) = 0 := extract_bit e 1 3 r1
  have h156 : (e 1 5 6 : ℕ) = 1 := extract_bit e 1 4 r1
  have h157 : (e 1 5 7 : ℕ) = 1 := extract_bit e 1 5 r1
  have h158 : (e 1 5 8 : ℕ) = 0 := extract_bit e 1 6 r1
  have h167 : (e 1 6 7 : ℕ) = 1 := extract_bit e 1 7 r1
  have h168 : (e 1 6 8 : ℕ) = 0 := extract_bit e 1 8 r1
  have h178 : (e 1 7 8 : ℕ) = 1 := extract_bit e 1 9 r1
  have h245 : (e 2 4 5 : ℕ) = 0 := extract_bit e 2 0 r2
  have h246 : (e 2 4 6 : ℕ) = 1 := extract_bit e 2 1 r2
  have h247 : (e 2 4 7 : ℕ) = 0 := extract_bit e 2 2 r2
  have h248 : (e 2 4 8 : ℕ) = 0 := extract_bit e 2 3 r2
  have h256 : (e 2 5 6 : ℕ) = 1 := extract_bit e 2 4 r2
  have h257 : (e 2 5 7 : ℕ) = 0 := extract_bit e 2 5 r2
  have h267 : (e 2 6 7 : ℕ) = 1 := extract_bit e 2 7 r2
  have h268 : (e 2 6 8 : ℕ) = 1 := extract_bit e 2 8 r2
  have h278 : (e 2 7 8 : ℕ) = 1 := extract_bit e 2 9 r2
  have h345 : (e 3 4 5 : ℕ) = 1 := extract_bit e 3 0 r3
  have h346 : (e 3 4 6 : ℕ) = 0 := extract_bit e 3 1 r3
  have h347 : (e 3 4 7 : ℕ) = 0 := extract_bit e 3 2 r3
  have h348 : (e 3 4 8 : ℕ) = 1 := extract_bit e 3 3 r3
  have h356 : (e 3 5 6 : ℕ) = 1 := extract_bit e 3 4 r3
  have h357 : (e 3 5 7 : ℕ) = 1 := extract_bit e 3 5 r3
  have h358 : (e 3 5 8 : ℕ) = 1 := extract_bit e 3 6 r3
  have h367 : (e 3 6 7 : ℕ) = 0 := extract_bit e 3 7 r3
  have h368 : (e 3 6 8 : ℕ) = 0 := extract_bit e 3 8 r3
  have h378 : (e 3 7 8 : ℕ) = 0 := extract_bit e 3 9 r3
  apply split_face (e 0 1 4)
  · intro h014
    have h015 : (e 0 1 5 : ℕ) = 0 := zero_of_not_one (fun h015 => reject law 0 1 4 5 h014 h015 h045 h145 (Or.inl rfl))
    have h016 : (e 0 1 6 : ℕ) = 1 := one_of_not_zero (fun h016 => reject law 0 1 4 6 h014 h016 h046 h146 (Or.inl rfl))
    have h018 : (e 0 1 8 : ℕ) = 1 := one_of_not_zero (fun h018 => reject law 0 1 4 8 h014 h018 h048 h148 (Or.inl rfl))
    have h017 : (e 0 1 7 : ℕ) = 0 := zero_of_not_one (fun h017 => reject law 0 1 6 7 h016 h017 h067 h167 (Or.inr rfl))
    apply split_face (e 0 2 4)
    · intro h024
      have h026 : (e 0 2 6 : ℕ) = 1 := one_of_not_zero (fun h026 => reject law 0 2 4 6 h024 h026 h046 h246 (Or.inl rfl))
      have h027 : (e 0 2 7 : ℕ) = 1 := one_of_not_zero (fun h027 => reject law 0 2 4 7 h024 h027 h047 h247 (Or.inl rfl))
      exact reject law 0 2 6 7 h026 h027 h067 h267 (Or.inr rfl)
    · intro h024
      apply split_face (e 0 2 6)
      · intro h026
        apply split_face (e 0 2 7)
        · intro h027
          have h028 : (e 0 2 8 : ℕ) = 1 := one_of_not_zero (fun h028 => reject law 0 2 7 8 h027 h028 h078 h278 (Or.inl rfl))
          apply split_face (e 0 1 2)
          · intro h012
            have h124 : (e 1 2 4 : ℕ) = 1 := one_of_not_zero (fun h124 => reject law 0 1 2 4 h012 h014 h024 h124 (Or.inl rfl))
            have h126 : (e 1 2 6 : ℕ) = 1 := one_of_not_zero (fun h126 => reject law 0 1 2 6 h012 h016 h026 h126 (Or.inl rfl))
            exact reject law 1 2 4 6 h124 h126 h146 h246 (Or.inr rfl)
          · intro h012
            have h127 : (e 1 2 7 : ℕ) = 1 := one_of_not_zero (fun h127 => reject law 0 1 2 7 h012 h017 h027 h127 (Or.inl rfl))
            have h128 : (e 1 2 8 : ℕ) = 0 := zero_of_not_one (fun h128 => reject law 0 1 2 8 h012 h018 h028 h128 (Or.inr rfl))
            have h126 : (e 1 2 6 : ℕ) = 0 := zero_of_not_one (fun h126 => reject law 1 2 6 7 h126 h127 h167 h267 (Or.inr rfl))
            exact reject law 1 2 6 8 h126 h128 h168 h268 (Or.inl rfl)
        · intro h027
          apply split_face (e 0 1 2)
          · intro h012
            have h124 : (e 1 2 4 : ℕ) = 1 := one_of_not_zero (fun h124 => reject law 0 1 2 4 h012 h014 h024 h124 (Or.inl rfl))
            have h126 : (e 1 2 6 : ℕ) = 1 := one_of_not_zero (fun h126 => reject law 0 1 2 6 h012 h016 h026 h126 (Or.inl rfl))
            exact reject law 1 2 4 6 h124 h126 h146 h246 (Or.inr rfl)
          · intro h012
            apply split_face (e 1 2 4)
            · intro h124
              have h127 : (e 1 2 7 : ℕ) = 1 := one_of_not_zero (fun h127 => reject law 1 2 4 7 h124 h127 h147 h247 (Or.inl rfl))
              have h128 : (e 1 2 8 : ℕ) = 0 := zero_of_not_one (fun h128 => reject law 1 2 4 8 h124 h128 h148 h248 (Or.inl rfl))
              have h126 : (e 1 2 6 : ℕ) = 0 := zero_of_not_one (fun h126 => reject law 1 2 6 7 h126 h127 h167 h267 (Or.inr rfl))
              exact reject law 1 2 6 8 h126 h128 h168 h268 (Or.inl rfl)
            · intro h124
              apply split_face (e 0 3 4)
              · intro h034
                have h035 : (e 0 3 5 : ℕ) = 1 := one_of_not_zero (fun h035 => reject law 0 3 4 5 h034 h035 h045 h345 (Or.inl rfl))
                have h037 : (e 0 3 7 : ℕ) = 1 := one_of_not_zero (fun h037 => reject law 0 3 4 7 h034 h037 h047 h347 (Or.inl rfl))
                exact reject law 0 3 5 7 h035 h037 h057 h357 (Or.inr rfl)
              · intro h034
                have h036 : (e 0 3 6 : ℕ) = 1 := one_of_not_zero (fun h036 => reject law 0 3 4 6 h034 h036 h046 h346 (Or.inl rfl))
                have h038 : (e 0 3 8 : ℕ) = 0 := zero_of_not_one (fun h038 => reject law 0 3 4 8 h034 h038 h048 h348 (Or.inr rfl))
                have h037 : (e 0 3 7 : ℕ) = 0 := zero_of_not_one (fun h037 => reject law 0 3 7 8 h037 h038 h078 h378 (Or.inl rfl))
                apply split_face (e 0 3 5)
                · intro h035
                  apply split_face (e 0 1 3)
                  · intro h013
                    have h134 : (e 1 3 4 : ℕ) = 1 := one_of_not_zero (fun h134 => reject law 0 1 3 4 h013 h014 h034 h134 (Or.inl rfl))
                    apply split_face (e 0 2 3)
                    · intro h023
                      have h123 : (e 1 2 3 : ℕ) = 1 := one_of_not_zero (fun h123 => reject law 0 1 2 3 h012 h013 h023 h123 (Or.inl rfl))
                      have h237 : (e 2 3 7 : ℕ) = 1 := one_of_not_zero (fun h237 => reject law 0 2 3 7 h023 h027 h037 h237 (Or.inl rfl))
                      have h234 : (e 2 3 4 : ℕ) = 0 := zero_of_not_one (fun h234 => reject law 1 2 3 4 h123 h124 h134 h234 (Or.inr rfl))
                      exact reject law 2 3 4 7 h234 h237 h247 h347 (Or.inl rfl)
                    · intro h023
                      have h234 : (e 2 3 4 : ℕ) = 0 := zero_of_not_one (fun h234 => reject law 0 2 3 4 h023 h024 h034 h234 (Or.inr rfl))
                      have h235 : (e 2 3 5 : ℕ) = 1 := one_of_not_zero (fun h235 => reject law 2 3 4 5 h234 h235 h245 h345 (Or.inl rfl))
                      have h236 : (e 2 3 6 : ℕ) = 1 := one_of_not_zero (fun h236 => reject law 2 3 4 6 h234 h236 h246 h346 (Or.inl rfl))
                      exact reject law 2 3 5 6 h235 h236 h256 h356 (Or.inr rfl)
                  · intro h013
                    have h135 : (e 1 3 5 : ℕ) = 1 := one_of_not_zero (fun h135 => reject law 0 1 3 5 h013 h015 h035 h135 (Or.inl rfl))
                    have h137 : (e 1 3 7 : ℕ) = 1 := one_of_not_zero (fun h137 => reject law 0 1 3 7 h013 h017 h037 h137 (Or.inl rfl))
                    exact reject law 1 3 5 7 h135 h137 h157 h357 (Or.inr rfl)
                · intro h035
                  apply split_face (e 0 1 3)
                  · intro h013
                    have h135 : (e 1 3 5 : ℕ) = 1 := one_of_not_zero (fun h135 => reject law 0 1 3 5 h013 h015 h035 h135 (Or.inl rfl))
                    have h137 : (e 1 3 7 : ℕ) = 0 := zero_of_not_one (fun h137 => reject law 0 1 3 7 h013 h017 h037 h137 (Or.inl rfl))
                    have h136 : (e 1 3 6 : ℕ) = 0 := zero_of_not_one (fun h136 => reject law 1 3 5 6 h135 h136 h156 h356 (Or.inr rfl))
                    exact reject law 1 3 6 7 h136 h137 h167 h367 (Or.inl rfl)
                  · intro h013
                    have h136 : (e 1 3 6 : ℕ) = 0 := zero_of_not_one (fun h136 => reject law 0 1 3 6 h013 h016 h036 h136 (Or.inr rfl))
                    have h137 : (e 1 3 7 : ℕ) = 1 := one_of_not_zero (fun h137 => reject law 0 1 3 7 h013 h017 h037 h137 (Or.inl rfl))
                    have h135 : (e 1 3 5 : ℕ) = 0 := zero_of_not_one (fun h135 => reject law 1 3 5 7 h135 h137 h157 h357 (Or.inr rfl))
                    have h138 : (e 1 3 8 : ℕ) = 1 := one_of_not_zero (fun h138 => reject law 1 3 5 8 h135 h138 h158 h358 (Or.inl rfl))
                    exact reject law 1 3 6 8 h136 h138 h168 h368 (Or.inl rfl)
      · intro h026
        have h027 : (e 0 2 7 : ℕ) = 0 := zero_of_not_one (fun h027 => reject law 0 2 6 7 h026 h027 h067 h267 (Or.inr rfl))
        have h028 : (e 0 2 8 : ℕ) = 0 := zero_of_not_one (fun h028 => reject law 0 2 6 8 h026 h028 h068 h268 (Or.inr rfl))
        exact reject law 0 2 7 8 h027 h028 h078 h278 (Or.inl rfl)
  · intro h014
    have h015 : (e 0 1 5 : ℕ) = 1 := one_of_not_zero (fun h015 => reject law 0 1 4 5 h014 h015 h045 h145 (Or.inl rfl))
    have h017 : (e 0 1 7 : ℕ) = 0 := zero_of_not_one (fun h017 => reject law 0 1 4 7 h014 h017 h047 h147 (Or.inr rfl))
    have h018 : (e 0 1 8 : ℕ) = 1 := one_of_not_zero (fun h018 => reject law 0 1 7 8 h017 h018 h078 h178 (Or.inl rfl))
    apply split_face (e 0 1 6)
    · intro h016
      apply split_face (e 0 2 4)
      · intro h024
        have h026 : (e 0 2 6 : ℕ) = 1 := one_of_not_zero (fun h026 => reject law 0 2 4 6 h024 h026 h046 h246 (Or.inl rfl))
        have h027 : (e 0 2 7 : ℕ) = 1 := one_of_not_zero (fun h027 => reject law 0 2 4 7 h024 h027 h047 h247 (Or.inl rfl))
        exact reject law 0 2 6 7 h026 h027 h067 h267 (Or.inr rfl)
      · intro h024
        have h025 : (e 0 2 5 : ℕ) = 1 := one_of_not_zero (fun h025 => reject law 0 2 4 5 h024 h025 h045 h245 (Or.inl rfl))
        apply split_face (e 0 2 6)
        · intro h026
          apply split_face (e 0 2 7)
          · intro h027
            apply split_face (e 0 1 2)
            · intro h012
              have h127 : (e 1 2 7 : ℕ) = 0 := zero_of_not_one (fun h127 => reject law 0 1 2 7 h012 h017 h027 h127 (Or.inl rfl))
              have h125 : (e 1 2 5 : ℕ) = 1 := one_of_not_zero (fun h125 => reject law 1 2 5 7 h125 h127 h157 h257 (Or.inl rfl))
              apply split_face (e 0 3 4)
              · intro h034
                have h035 : (e 0 3 5 : ℕ) = 1 := one_of_not_zero (fun h035 => reject law 0 3 4 5 h034 h035 h045 h345 (Or.inl rfl))
                have h037 : (e 0 3 7 : ℕ) = 1 := one_of_not_zero (fun h037 => reject law 0 3 4 7 h034 h037 h047 h347 (Or.inl rfl))
                exact reject law 0 3 5 7 h035 h037 h057 h357 (Or.inr rfl)
              · intro h034
                have h036 : (e 0 3 6 : ℕ) = 1 := one_of_not_zero (fun h036 => reject law 0 3 4 6 h034 h036 h046 h346 (Or.inl rfl))
                apply split_face (e 0 3 5)
                · intro h035
                  apply split_face (e 0 1 3)
                  · intro h013
                    have h135 : (e 1 3 5 : ℕ) = 1 := one_of_not_zero (fun h135 => reject law 0 1 3 5 h013 h015 h035 h135 (Or.inl rfl))
                    have h136 : (e 1 3 6 : ℕ) = 1 := one_of_not_zero (fun h136 => reject law 0 1 3 6 h013 h016 h036 h136 (Or.inl rfl))
                    exact reject law 1 3 5 6 h135 h136 h156 h356 (Or.inr rfl)
                  · intro h013
                    have h134 : (e 1 3 4 : ℕ) = 0 := zero_of_not_one (fun h134 => reject law 0 1 3 4 h013 h014 h034 h134 (Or.inr rfl))
                    have h135 : (e 1 3 5 : ℕ) = 1 := one_of_not_zero (fun h135 => reject law 1 3 4 5 h134 h135 h145 h345 (Or.inl rfl))
                    have h136 : (e 1 3 6 : ℕ) = 1 := one_of_not_zero (fun h136 => reject law 1 3 4 6 h134 h136 h146 h346 (Or.inl rfl))
                    exact reject law 1 3 5 6 h135 h136 h156 h356 (Or.inr rfl)
                · intro h035
                  apply split_face (e 0 1 3)
                  · intro h013
                    have h136 : (e 1 3 6 : ℕ) = 1 := one_of_not_zero (fun h136 => reject law 0 1 3 6 h013 h016 h036 h136 (Or.inl rfl))
                    have h135 : (e 1 3 5 : ℕ) = 0 := zero_of_not_one (fun h135 => reject law 1 3 5 6 h135 h136 h156 h356 (Or.inr rfl))
                    apply split_face (e 0 2 3)
                    · intro h023
                      have h123 : (e 1 2 3 : ℕ) = 0 := zero_of_not_one (fun h123 => reject law 0 1 2 3 h012 h013 h023 h123 (Or.inl rfl))
                      have h236 : (e 2 3 6 : ℕ) = 1 := one_of_not_zero (fun h236 => reject law 0 2 3 6 h023 h026 h036 h236 (Or.inl rfl))
                      have h235 : (e 2 3 5 : ℕ) = 1 := one_of_not_zero (fun h235 => reject law 1 2 3 5 h123 h125 h135 h235 (Or.inl rfl))
                      exact reject law 2 3 5 6 h235 h236 h256 h356 (Or.inr rfl)
                    · intro h023
                      have h234 : (e 2 3 4 : ℕ) = 0 := zero_of_not_one (fun h234 => reject law 0 2 3 4 h023 h024 h034 h234 (Or.inr rfl))
                      have h235 : (e 2 3 5 : ℕ) = 0 := zero_of_not_one (fun h235 => reject law 0 2 3 5 h023 h025 h035 h235 (Or.inr rfl))
                      exact reject law 2 3 4 5 h234 h235 h245 h345 (Or.inl rfl)
                  · intro h013
                    have h134 : (e 1 3 4 : ℕ) = 0 := zero_of_not_one (fun h134 => reject law 0 1 3 4 h013 h014 h034 h134 (Or.inr rfl))
                    have h135 : (e 1 3 5 : ℕ) = 0 := zero_of_not_one (fun h135 => reject law 0 1 3 5 h013 h015 h035 h135 (Or.inr rfl))
                    exact reject law 1 3 4 5 h134 h135 h145 h345 (Or.inl rfl)
            · intro h012
              have h126 : (e 1 2 6 : ℕ) = 1 := one_of_not_zero (fun h126 => reject law 0 1 2 6 h012 h016 h026 h126 (Or.inl rfl))
              have h127 : (e 1 2 7 : ℕ) = 1 := one_of_not_zero (fun h127 => reject law 0 1 2 7 h012 h017 h027 h127 (Or.inl rfl))
              exact reject law 1 2 6 7 h126 h127 h167 h267 (Or.inr rfl)
          · intro h027
            apply split_face (e 0 1 2)
            · intro h012
              have h126 : (e 1 2 6 : ℕ) = 0 := zero_of_not_one (fun h126 => reject law 0 1 2 6 h012 h016 h026 h126 (Or.inl rfl))
              have h127 : (e 1 2 7 : ℕ) = 1 := one_of_not_zero (fun h127 => reject law 0 1 2 7 h012 h017 h027 h127 (Or.inl rfl))
              have h128 : (e 1 2 8 : ℕ) = 1 := one_of_not_zero (fun h128 => reject law 1 2 6 8 h126 h128 h168 h268 (Or.inl rfl))
              exact reject law 1 2 7 8 h127 h128 h178 h278 (Or.inr rfl)
            · intro h012
              have h124 : (e 1 2 4 : ℕ) = 0 := zero_of_not_one (fun h124 => reject law 0 1 2 4 h012 h014 h024 h124 (Or.inr rfl))
              have h126 : (e 1 2 6 : ℕ) = 1 := one_of_not_zero (fun h126 => reject law 0 1 2 6 h012 h016 h026 h126 (Or.inl rfl))
              have h127 : (e 1 2 7 : ℕ) = 1 := one_of_not_zero (fun h127 => reject law 1 2 4 7 h124 h127 h147 h247 (Or.inl rfl))
              exact reject law 1 2 6 7 h126 h127 h167 h267 (Or.inr rfl)
        · intro h026
          have h027 : (e 0 2 7 : ℕ) = 0 := zero_of_not_one (fun h027 => reject law 0 2 6 7 h026 h027 h067 h267 (Or.inr rfl))
          have h028 : (e 0 2 8 : ℕ) = 0 := zero_of_not_one (fun h028 => reject law 0 2 6 8 h026 h028 h068 h268 (Or.inr rfl))
          exact reject law 0 2 7 8 h027 h028 h078 h278 (Or.inl rfl)
    · intro h016
      apply split_face (e 0 2 4)
      · intro h024
        have h026 : (e 0 2 6 : ℕ) = 1 := one_of_not_zero (fun h026 => reject law 0 2 4 6 h024 h026 h046 h246 (Or.inl rfl))
        have h027 : (e 0 2 7 : ℕ) = 1 := one_of_not_zero (fun h027 => reject law 0 2 4 7 h024 h027 h047 h247 (Or.inl rfl))
        exact reject law 0 2 6 7 h026 h027 h067 h267 (Or.inr rfl)
      · intro h024
        apply split_face (e 0 2 6)
        · intro h026
          apply split_face (e 0 2 7)
          · intro h027
            have h028 : (e 0 2 8 : ℕ) = 1 := one_of_not_zero (fun h028 => reject law 0 2 7 8 h027 h028 h078 h278 (Or.inl rfl))
            apply split_face (e 0 1 2)
            · intro h012
              have h126 : (e 1 2 6 : ℕ) = 1 := one_of_not_zero (fun h126 => reject law 0 1 2 6 h012 h016 h026 h126 (Or.inl rfl))
              have h127 : (e 1 2 7 : ℕ) = 0 := zero_of_not_one (fun h127 => reject law 0 1 2 7 h012 h017 h027 h127 (Or.inl rfl))
              have h124 : (e 1 2 4 : ℕ) = 0 := zero_of_not_one (fun h124 => reject law 1 2 4 6 h124 h126 h146 h246 (Or.inr rfl))
              exact reject law 1 2 4 7 h124 h127 h147 h247 (Or.inl rfl)
            · intro h012
              have h127 : (e 1 2 7 : ℕ) = 1 := one_of_not_zero (fun h127 => reject law 0 1 2 7 h012 h017 h027 h127 (Or.inl rfl))
              have h128 : (e 1 2 8 : ℕ) = 0 := zero_of_not_one (fun h128 => reject law 0 1 2 8 h012 h018 h028 h128 (Or.inr rfl))
              have h126 : (e 1 2 6 : ℕ) = 0 := zero_of_not_one (fun h126 => reject law 1 2 6 7 h126 h127 h167 h267 (Or.inr rfl))
              exact reject law 1 2 6 8 h126 h128 h168 h268 (Or.inl rfl)
          · intro h027
            apply split_face (e 0 2 8)
            · intro h028
              apply split_face (e 0 1 2)
              · intro h012
                have h126 : (e 1 2 6 : ℕ) = 1 := one_of_not_zero (fun h126 => reject law 0 1 2 6 h012 h016 h026 h126 (Or.inl rfl))
                have h128 : (e 1 2 8 : ℕ) = 1 := one_of_not_zero (fun h128 => reject law 0 1 2 8 h012 h018 h028 h128 (Or.inl rfl))
                have h124 : (e 1 2 4 : ℕ) = 0 := zero_of_not_one (fun h124 => reject law 1 2 4 6 h124 h126 h146 h246 (Or.inr rfl))
                exact reject law 1 2 4 8 h124 h128 h148 h248 (Or.inl rfl)
              · intro h012
                have h124 : (e 1 2 4 : ℕ) = 0 := zero_of_not_one (fun h124 => reject law 0 1 2 4 h012 h014 h024 h124 (Or.inr rfl))
                have h127 : (e 1 2 7 : ℕ) = 1 := one_of_not_zero (fun h127 => reject law 1 2 4 7 h124 h127 h147 h247 (Or.inl rfl))
                have h128 : (e 1 2 8 : ℕ) = 0 := zero_of_not_one (fun h128 => reject law 1 2 4 8 h124 h128 h148 h248 (Or.inl rfl))
                have h126 : (e 1 2 6 : ℕ) = 0 := zero_of_not_one (fun h126 => reject law 1 2 6 7 h126 h127 h167 h267 (Or.inr rfl))
                exact reject law 1 2 6 8 h126 h128 h168 h268 (Or.inl rfl)
            · intro h028
              apply split_face (e 0 1 2)
              · intro h012
                have h126 : (e 1 2 6 : ℕ) = 1 := one_of_not_zero (fun h126 => reject law 0 1 2 6 h012 h016 h026 h126 (Or.inl rfl))
                have h127 : (e 1 2 7 : ℕ) = 1 := one_of_not_zero (fun h127 => reject law 0 1 2 7 h012 h017 h027 h127 (Or.inl rfl))
                exact reject law 1 2 6 7 h126 h127 h167 h267 (Or.inr rfl)
              · intro h012
                have h124 : (e 1 2 4 : ℕ) = 0 := zero_of_not_one (fun h124 => reject law 0 1 2 4 h012 h014 h024 h124 (Or.inr rfl))
                have h128 : (e 1 2 8 : ℕ) = 0 := zero_of_not_one (fun h128 => reject law 0 1 2 8 h012 h018 h028 h128 (Or.inr rfl))
                have h127 : (e 1 2 7 : ℕ) = 1 := one_of_not_zero (fun h127 => reject law 1 2 4 7 h124 h127 h147 h247 (Or.inl rfl))
                have h126 : (e 1 2 6 : ℕ) = 0 := zero_of_not_one (fun h126 => reject law 1 2 6 7 h126 h127 h167 h267 (Or.inr rfl))
                exact reject law 1 2 6 8 h126 h128 h168 h268 (Or.inl rfl)
        · intro h026
          have h027 : (e 0 2 7 : ℕ) = 0 := zero_of_not_one (fun h027 => reject law 0 2 6 7 h026 h027 h067 h267 (Or.inr rfl))
          have h028 : (e 0 2 8 : ℕ) = 0 := zero_of_not_one (fun h028 => reject law 0 2 6 8 h026 h028 h068 h268 (Or.inr rfl))
          exact reject law 0 2 7 8 h027 h028 h078 h278 (Or.inl rfl)

theorem excluded_10 (H : Graph) (law : W390LinkVC.CleanLaw (W390FaceLaw.bit H))
    (_fixed : HeavyFixed H)
    (r0 : rowMask (W390FaceLaw.bit H) 0 = 840)
    (r1 : rowMask (W390FaceLaw.bit H) 1 = 658)
    (r2 : rowMask (W390FaceLaw.bit H) 2 = 914)
    (r3 : rowMask (W390FaceLaw.bit H) 3 = 121) : False := by
  let e : Signal := W390FaceLaw.bit H
  have h045 : (e 0 4 5 : ℕ) = 0 := extract_bit e 0 0 r0
  have h046 : (e 0 4 6 : ℕ) = 0 := extract_bit e 0 1 r0
  have h047 : (e 0 4 7 : ℕ) = 0 := extract_bit e 0 2 r0
  have h048 : (e 0 4 8 : ℕ) = 1 := extract_bit e 0 3 r0
  have h058 : (e 0 5 8 : ℕ) = 1 := extract_bit e 0 6 r0
  have h068 : (e 0 6 8 : ℕ) = 1 := extract_bit e 0 8 r0
  have h078 : (e 0 7 8 : ℕ) = 1 := extract_bit e 0 9 r0
  have h145 : (e 1 4 5 : ℕ) = 0 := extract_bit e 1 0 r1
  have h146 : (e 1 4 6 : ℕ) = 1 := extract_bit e 1 1 r1
  have h147 : (e 1 4 7 : ℕ) = 0 := extract_bit e 1 2 r1
  have h148 : (e 1 4 8 : ℕ) = 0 := extract_bit e 1 3 r1
  have h156 : (e 1 5 6 : ℕ) = 1 := extract_bit e 1 4 r1
  have h158 : (e 1 5 8 : ℕ) = 0 := extract_bit e 1 6 r1
  have h168 : (e 1 6 8 : ℕ) = 0 := extract_bit e 1 8 r1
  have h178 : (e 1 7 8 : ℕ) = 1 := extract_bit e 1 9 r1
  have h245 : (e 2 4 5 : ℕ) = 0 := extract_bit e 2 0 r2
  have h246 : (e 2 4 6 : ℕ) = 1 := extract_bit e 2 1 r2
  have h247 : (e 2 4 7 : ℕ) = 0 := extract_bit e 2 2 r2
  have h248 : (e 2 4 8 : ℕ) = 0 := extract_bit e 2 3 r2
  have h256 : (e 2 5 6 : ℕ) = 1 := extract_bit e 2 4 r2
  have h258 : (e 2 5 8 : ℕ) = 0 := extract_bit e 2 6 r2
  have h268 : (e 2 6 8 : ℕ) = 1 := extract_bit e 2 8 r2
  have h278 : (e 2 7 8 : ℕ) = 1 := extract_bit e 2 9 r2
  have h345 : (e 3 4 5 : ℕ) = 1 := extract_bit e 3 0 r3
  have h346 : (e 3 4 6 : ℕ) = 0 := extract_bit e 3 1 r3
  have h348 : (e 3 4 8 : ℕ) = 1 := extract_bit e 3 3 r3
  have h356 : (e 3 5 6 : ℕ) = 1 := extract_bit e 3 4 r3
  have h358 : (e 3 5 8 : ℕ) = 1 := extract_bit e 3 6 r3
  have h368 : (e 3 6 8 : ℕ) = 0 := extract_bit e 3 8 r3
  apply split_face (e 0 1 4)
  · intro h014
    have h015 : (e 0 1 5 : ℕ) = 0 := zero_of_not_one (fun h015 => reject law 0 1 4 5 h014 h015 h045 h145 (Or.inl rfl))
    have h016 : (e 0 1 6 : ℕ) = 1 := one_of_not_zero (fun h016 => reject law 0 1 4 6 h014 h016 h046 h146 (Or.inl rfl))
    have h017 : (e 0 1 7 : ℕ) = 0 := zero_of_not_one (fun h017 => reject law 0 1 4 7 h014 h017 h047 h147 (Or.inl rfl))
    have h018 : (e 0 1 8 : ℕ) = 1 := one_of_not_zero (fun h018 => reject law 0 1 4 8 h014 h018 h048 h148 (Or.inl rfl))
    apply split_face (e 0 2 4)
    · intro h024
      have h026 : (e 0 2 6 : ℕ) = 1 := one_of_not_zero (fun h026 => reject law 0 2 4 6 h024 h026 h046 h246 (Or.inl rfl))
      have h028 : (e 0 2 8 : ℕ) = 1 := one_of_not_zero (fun h028 => reject law 0 2 4 8 h024 h028 h048 h248 (Or.inl rfl))
      exact reject law 0 2 6 8 h026 h028 h068 h268 (Or.inr rfl)
    · intro h024
      have h025 : (e 0 2 5 : ℕ) = 1 := one_of_not_zero (fun h025 => reject law 0 2 4 5 h024 h025 h045 h245 (Or.inl rfl))
      have h027 : (e 0 2 7 : ℕ) = 1 := one_of_not_zero (fun h027 => reject law 0 2 4 7 h024 h027 h047 h247 (Or.inl rfl))
      have h028 : (e 0 2 8 : ℕ) = 0 := zero_of_not_one (fun h028 => reject law 0 2 7 8 h027 h028 h078 h278 (Or.inr rfl))
      apply split_face (e 0 2 6)
      · intro h026
        apply split_face (e 0 1 2)
        · intro h012
          have h124 : (e 1 2 4 : ℕ) = 1 := one_of_not_zero (fun h124 => reject law 0 1 2 4 h012 h014 h024 h124 (Or.inl rfl))
          have h126 : (e 1 2 6 : ℕ) = 1 := one_of_not_zero (fun h126 => reject law 0 1 2 6 h012 h016 h026 h126 (Or.inl rfl))
          exact reject law 1 2 4 6 h124 h126 h146 h246 (Or.inr rfl)
        · intro h012
          apply split_face (e 1 2 4)
          · intro h124
            have h128 : (e 1 2 8 : ℕ) = 0 := zero_of_not_one (fun h128 => reject law 1 2 4 8 h124 h128 h148 h248 (Or.inl rfl))
            have h126 : (e 1 2 6 : ℕ) = 1 := one_of_not_zero (fun h126 => reject law 1 2 6 8 h126 h128 h168 h268 (Or.inl rfl))
            apply split_face (e 0 3 4)
            · intro h034
              have h035 : (e 0 3 5 : ℕ) = 1 := one_of_not_zero (fun h035 => reject law 0 3 4 5 h034 h035 h045 h345 (Or.inl rfl))
              have h036 : (e 0 3 6 : ℕ) = 0 := zero_of_not_one (fun h036 => reject law 0 3 4 6 h034 h036 h046 h346 (Or.inl rfl))
              have h038 : (e 0 3 8 : ℕ) = 0 := zero_of_not_one (fun h038 => reject law 0 3 5 8 h035 h038 h058 h358 (Or.inr rfl))
              exact reject law 0 3 6 8 h036 h038 h068 h368 (Or.inl rfl)
            · intro h034
              have h036 : (e 0 3 6 : ℕ) = 1 := one_of_not_zero (fun h036 => reject law 0 3 4 6 h034 h036 h046 h346 (Or.inl rfl))
              have h038 : (e 0 3 8 : ℕ) = 0 := zero_of_not_one (fun h038 => reject law 0 3 4 8 h034 h038 h048 h348 (Or.inr rfl))
              apply split_face (e 0 3 5)
              · intro h035
                apply split_face (e 0 1 3)
                · intro h013
                  have h134 : (e 1 3 4 : ℕ) = 1 := one_of_not_zero (fun h134 => reject law 0 1 3 4 h013 h014 h034 h134 (Or.inl rfl))
                  have h138 : (e 1 3 8 : ℕ) = 1 := one_of_not_zero (fun h138 => reject law 0 1 3 8 h013 h018 h038 h138 (Or.inl rfl))
                  have h136 : (e 1 3 6 : ℕ) = 1 := one_of_not_zero (fun h136 => reject law 1 3 6 8 h136 h138 h168 h368 (Or.inl rfl))
                  apply split_face (e 0 2 3)
                  · intro h023
                    have h123 : (e 1 2 3 : ℕ) = 1 := one_of_not_zero (fun h123 => reject law 0 1 2 3 h012 h013 h023 h123 (Or.inl rfl))
                    have h236 : (e 2 3 6 : ℕ) = 1 := one_of_not_zero (fun h236 => reject law 0 2 3 6 h023 h026 h036 h236 (Or.inl rfl))
                    exact reject law 1 2 3 6 h123 h126 h136 h236 (Or.inr rfl)
                  · intro h023
                    have h234 : (e 2 3 4 : ℕ) = 0 := zero_of_not_one (fun h234 => reject law 0 2 3 4 h023 h024 h034 h234 (Or.inr rfl))
                    have h123 : (e 1 2 3 : ℕ) = 1 := one_of_not_zero (fun h123 => reject law 1 2 3 4 h123 h124 h134 h234 (Or.inl rfl))
                    have h236 : (e 2 3 6 : ℕ) = 0 := zero_of_not_one (fun h236 => reject law 1 2 3 6 h123 h126 h136 h236 (Or.inr rfl))
                    exact reject law 2 3 4 6 h234 h236 h246 h346 (Or.inl rfl)
                · intro h013
                  have h136 : (e 1 3 6 : ℕ) = 0 := zero_of_not_one (fun h136 => reject law 0 1 3 6 h013 h016 h036 h136 (Or.inr rfl))
                  have h134 : (e 1 3 4 : ℕ) = 1 := one_of_not_zero (fun h134 => reject law 1 3 4 6 h134 h136 h146 h346 (Or.inl rfl))
                  apply split_face (e 0 2 3)
                  · intro h023
                    have h235 : (e 2 3 5 : ℕ) = 1 := one_of_not_zero (fun h235 => reject law 0 2 3 5 h023 h025 h035 h235 (Or.inl rfl))
                    have h236 : (e 2 3 6 : ℕ) = 1 := one_of_not_zero (fun h236 => reject law 0 2 3 6 h023 h026 h036 h236 (Or.inl rfl))
                    exact reject law 2 3 5 6 h235 h236 h256 h356 (Or.inr rfl)
                  · intro h023
                    have h123 : (e 1 2 3 : ℕ) = 0 := zero_of_not_one (fun h123 => reject law 0 1 2 3 h012 h013 h023 h123 (Or.inr rfl))
                    have h234 : (e 2 3 4 : ℕ) = 0 := zero_of_not_one (fun h234 => reject law 0 2 3 4 h023 h024 h034 h234 (Or.inr rfl))
                    exact reject law 1 2 3 4 h123 h124 h134 h234 (Or.inl rfl)
              · intro h035
                apply split_face (e 0 1 3)
                · intro h013
                  have h135 : (e 1 3 5 : ℕ) = 1 := one_of_not_zero (fun h135 => reject law 0 1 3 5 h013 h015 h035 h135 (Or.inl rfl))
                  have h138 : (e 1 3 8 : ℕ) = 1 := one_of_not_zero (fun h138 => reject law 0 1 3 8 h013 h018 h038 h138 (Or.inl rfl))
                  have h136 : (e 1 3 6 : ℕ) = 0 := zero_of_not_one (fun h136 => reject law 1 3 5 6 h135 h136 h156 h356 (Or.inr rfl))
                  exact reject law 1 3 6 8 h136 h138 h168 h368 (Or.inl rfl)
                · intro h013
                  have h136 : (e 1 3 6 : ℕ) = 0 := zero_of_not_one (fun h136 => reject law 0 1 3 6 h013 h016 h036 h136 (Or.inr rfl))
                  have h134 : (e 1 3 4 : ℕ) = 1 := one_of_not_zero (fun h134 => reject law 1 3 4 6 h134 h136 h146 h346 (Or.inl rfl))
                  apply split_face (e 0 2 3)
                  · intro h023
                    have h236 : (e 2 3 6 : ℕ) = 1 := one_of_not_zero (fun h236 => reject law 0 2 3 6 h023 h026 h036 h236 (Or.inl rfl))
                    have h238 : (e 2 3 8 : ℕ) = 0 := zero_of_not_one (fun h238 => reject law 0 2 3 8 h023 h028 h038 h238 (Or.inl rfl))
                    have h235 : (e 2 3 5 : ℕ) = 0 := zero_of_not_one (fun h235 => reject law 2 3 5 6 h235 h236 h256 h356 (Or.inr rfl))
                    exact reject law 2 3 5 8 h235 h238 h258 h358 (Or.inl rfl)
                  · intro h023
                    have h123 : (e 1 2 3 : ℕ) = 0 := zero_of_not_one (fun h123 => reject law 0 1 2 3 h012 h013 h023 h123 (Or.inr rfl))
                    have h234 : (e 2 3 4 : ℕ) = 0 := zero_of_not_one (fun h234 => reject law 0 2 3 4 h023 h024 h034 h234 (Or.inr rfl))
                    exact reject law 1 2 3 4 h123 h124 h134 h234 (Or.inl rfl)
          · intro h124
            have h127 : (e 1 2 7 : ℕ) = 1 := one_of_not_zero (fun h127 => reject law 1 2 4 7 h124 h127 h147 h247 (Or.inl rfl))
            have h128 : (e 1 2 8 : ℕ) = 1 := one_of_not_zero (fun h128 => reject law 1 2 4 8 h124 h128 h148 h248 (Or.inl rfl))
            exact reject law 1 2 7 8 h127 h128 h178 h278 (Or.inr rfl)
      · intro h026
        apply split_face (e 0 1 2)
        · intro h012
          have h127 : (e 1 2 7 : ℕ) = 1 := one_of_not_zero (fun h127 => reject law 0 1 2 7 h012 h017 h027 h127 (Or.inl rfl))
          have h128 : (e 1 2 8 : ℕ) = 1 := one_of_not_zero (fun h128 => reject law 0 1 2 8 h012 h018 h028 h128 (Or.inl rfl))
          exact reject law 1 2 7 8 h127 h128 h178 h278 (Or.inr rfl)
        · intro h012
          have h126 : (e 1 2 6 : ℕ) = 0 := zero_of_not_one (fun h126 => reject law 0 1 2 6 h012 h016 h026 h126 (Or.inr rfl))
          have h128 : (e 1 2 8 : ℕ) = 1 := one_of_not_zero (fun h128 => reject law 1 2 6 8 h126 h128 h168 h268 (Or.inl rfl))
          have h127 : (e 1 2 7 : ℕ) = 0 := zero_of_not_one (fun h127 => reject law 1 2 7 8 h127 h128 h178 h278 (Or.inr rfl))
          have h124 : (e 1 2 4 : ℕ) = 0 := zero_of_not_one (fun h124 => reject law 1 2 4 7 h124 h127 h147 h247 (Or.inl rfl))
          exact reject law 1 2 4 8 h124 h128 h148 h248 (Or.inl rfl)
  · intro h014
    have h015 : (e 0 1 5 : ℕ) = 1 := one_of_not_zero (fun h015 => reject law 0 1 4 5 h014 h015 h045 h145 (Or.inl rfl))
    have h017 : (e 0 1 7 : ℕ) = 1 := one_of_not_zero (fun h017 => reject law 0 1 4 7 h014 h017 h047 h147 (Or.inl rfl))
    have h018 : (e 0 1 8 : ℕ) = 0 := zero_of_not_one (fun h018 => reject law 0 1 7 8 h017 h018 h078 h178 (Or.inr rfl))
    have h016 : (e 0 1 6 : ℕ) = 1 := one_of_not_zero (fun h016 => reject law 0 1 6 8 h016 h018 h068 h168 (Or.inl rfl))
    apply split_face (e 0 2 4)
    · intro h024
      have h026 : (e 0 2 6 : ℕ) = 1 := one_of_not_zero (fun h026 => reject law 0 2 4 6 h024 h026 h046 h246 (Or.inl rfl))
      have h028 : (e 0 2 8 : ℕ) = 1 := one_of_not_zero (fun h028 => reject law 0 2 4 8 h024 h028 h048 h248 (Or.inl rfl))
      exact reject law 0 2 6 8 h026 h028 h068 h268 (Or.inr rfl)
    · intro h024
      have h025 : (e 0 2 5 : ℕ) = 1 := one_of_not_zero (fun h025 => reject law 0 2 4 5 h024 h025 h045 h245 (Or.inl rfl))
      have h027 : (e 0 2 7 : ℕ) = 1 := one_of_not_zero (fun h027 => reject law 0 2 4 7 h024 h027 h047 h247 (Or.inl rfl))
      have h028 : (e 0 2 8 : ℕ) = 0 := zero_of_not_one (fun h028 => reject law 0 2 7 8 h027 h028 h078 h278 (Or.inr rfl))
      apply split_face (e 0 2 6)
      · intro h026
        apply split_face (e 0 1 2)
        · intro h012
          have h126 : (e 1 2 6 : ℕ) = 1 := one_of_not_zero (fun h126 => reject law 0 1 2 6 h012 h016 h026 h126 (Or.inl rfl))
          have h125 : (e 1 2 5 : ℕ) = 0 := zero_of_not_one (fun h125 => reject law 1 2 5 6 h125 h126 h156 h256 (Or.inr rfl))
          apply split_face (e 0 3 4)
          · intro h034
            have h035 : (e 0 3 5 : ℕ) = 1 := one_of_not_zero (fun h035 => reject law 0 3 4 5 h034 h035 h045 h345 (Or.inl rfl))
            have h036 : (e 0 3 6 : ℕ) = 0 := zero_of_not_one (fun h036 => reject law 0 3 4 6 h034 h036 h046 h346 (Or.inl rfl))
            have h038 : (e 0 3 8 : ℕ) = 0 := zero_of_not_one (fun h038 => reject law 0 3 5 8 h035 h038 h058 h358 (Or.inr rfl))
            exact reject law 0 3 6 8 h036 h038 h068 h368 (Or.inl rfl)
          · intro h034
            have h036 : (e 0 3 6 : ℕ) = 1 := one_of_not_zero (fun h036 => reject law 0 3 4 6 h034 h036 h046 h346 (Or.inl rfl))
            have h038 : (e 0 3 8 : ℕ) = 0 := zero_of_not_one (fun h038 => reject law 0 3 4 8 h034 h038 h048 h348 (Or.inr rfl))
            apply split_face (e 0 3 5)
            · intro h035
              apply split_face (e 0 2 3)
              · intro h023
                have h235 : (e 2 3 5 : ℕ) = 1 := one_of_not_zero (fun h235 => reject law 0 2 3 5 h023 h025 h035 h235 (Or.inl rfl))
                have h236 : (e 2 3 6 : ℕ) = 1 := one_of_not_zero (fun h236 => reject law 0 2 3 6 h023 h026 h036 h236 (Or.inl rfl))
                exact reject law 2 3 5 6 h235 h236 h256 h356 (Or.inr rfl)
              · intro h023
                have h234 : (e 2 3 4 : ℕ) = 0 := zero_of_not_one (fun h234 => reject law 0 2 3 4 h023 h024 h034 h234 (Or.inr rfl))
                have h235 : (e 2 3 5 : ℕ) = 1 := one_of_not_zero (fun h235 => reject law 2 3 4 5 h234 h235 h245 h345 (Or.inl rfl))
                have h236 : (e 2 3 6 : ℕ) = 1 := one_of_not_zero (fun h236 => reject law 2 3 4 6 h234 h236 h246 h346 (Or.inl rfl))
                exact reject law 2 3 5 6 h235 h236 h256 h356 (Or.inr rfl)
            · intro h035
              apply split_face (e 0 1 3)
              · intro h013
                have h138 : (e 1 3 8 : ℕ) = 0 := zero_of_not_one (fun h138 => reject law 0 1 3 8 h013 h018 h038 h138 (Or.inl rfl))
                have h135 : (e 1 3 5 : ℕ) = 1 := one_of_not_zero (fun h135 => reject law 1 3 5 8 h135 h138 h158 h358 (Or.inl rfl))
                apply split_face (e 0 2 3)
                · intro h023
                  have h123 : (e 1 2 3 : ℕ) = 0 := zero_of_not_one (fun h123 => reject law 0 1 2 3 h012 h013 h023 h123 (Or.inl rfl))
                  have h236 : (e 2 3 6 : ℕ) = 1 := one_of_not_zero (fun h236 => reject law 0 2 3 6 h023 h026 h036 h236 (Or.inl rfl))
                  have h235 : (e 2 3 5 : ℕ) = 1 := one_of_not_zero (fun h235 => reject law 1 2 3 5 h123 h125 h135 h235 (Or.inl rfl))
                  exact reject law 2 3 5 6 h235 h236 h256 h356 (Or.inr rfl)
                · intro h023
                  have h234 : (e 2 3 4 : ℕ) = 0 := zero_of_not_one (fun h234 => reject law 0 2 3 4 h023 h024 h034 h234 (Or.inr rfl))
                  have h235 : (e 2 3 5 : ℕ) = 0 := zero_of_not_one (fun h235 => reject law 0 2 3 5 h023 h025 h035 h235 (Or.inr rfl))
                  exact reject law 2 3 4 5 h234 h235 h245 h345 (Or.inl rfl)
              · intro h013
                have h134 : (e 1 3 4 : ℕ) = 0 := zero_of_not_one (fun h134 => reject law 0 1 3 4 h013 h014 h034 h134 (Or.inr rfl))
                have h135 : (e 1 3 5 : ℕ) = 0 := zero_of_not_one (fun h135 => reject law 0 1 3 5 h013 h015 h035 h135 (Or.inr rfl))
                exact reject law 1 3 4 5 h134 h135 h145 h345 (Or.inl rfl)
        · intro h012
          have h124 : (e 1 2 4 : ℕ) = 0 := zero_of_not_one (fun h124 => reject law 0 1 2 4 h012 h014 h024 h124 (Or.inr rfl))
          have h128 : (e 1 2 8 : ℕ) = 1 := one_of_not_zero (fun h128 => reject law 0 1 2 8 h012 h018 h028 h128 (Or.inl rfl))
          exact reject law 1 2 4 8 h124 h128 h148 h248 (Or.inl rfl)
      · intro h026
        apply split_face (e 0 1 2)
        · intro h012
          have h128 : (e 1 2 8 : ℕ) = 0 := zero_of_not_one (fun h128 => reject law 0 1 2 8 h012 h018 h028 h128 (Or.inl rfl))
          have h125 : (e 1 2 5 : ℕ) = 0 := zero_of_not_one (fun h125 => reject law 1 2 5 8 h125 h128 h158 h258 (Or.inl rfl))
          have h126 : (e 1 2 6 : ℕ) = 1 := one_of_not_zero (fun h126 => reject law 1 2 6 8 h126 h128 h168 h268 (Or.inl rfl))
          apply split_face (e 0 3 4)
          · intro h034
            have h035 : (e 0 3 5 : ℕ) = 1 := one_of_not_zero (fun h035 => reject law 0 3 4 5 h034 h035 h045 h345 (Or.inl rfl))
            have h036 : (e 0 3 6 : ℕ) = 0 := zero_of_not_one (fun h036 => reject law 0 3 4 6 h034 h036 h046 h346 (Or.inl rfl))
            have h038 : (e 0 3 8 : ℕ) = 0 := zero_of_not_one (fun h038 => reject law 0 3 5 8 h035 h038 h058 h358 (Or.inr rfl))
            exact reject law 0 3 6 8 h036 h038 h068 h368 (Or.inl rfl)
          · intro h034
            have h036 : (e 0 3 6 : ℕ) = 1 := one_of_not_zero (fun h036 => reject law 0 3 4 6 h034 h036 h046 h346 (Or.inl rfl))
            have h038 : (e 0 3 8 : ℕ) = 0 := zero_of_not_one (fun h038 => reject law 0 3 4 8 h034 h038 h048 h348 (Or.inr rfl))
            apply split_face (e 0 3 5)
            · intro h035
              apply split_face (e 0 1 3)
              · intro h013
                have h135 : (e 1 3 5 : ℕ) = 1 := one_of_not_zero (fun h135 => reject law 0 1 3 5 h013 h015 h035 h135 (Or.inl rfl))
                have h136 : (e 1 3 6 : ℕ) = 0 := zero_of_not_one (fun h136 => reject law 1 3 5 6 h135 h136 h156 h356 (Or.inr rfl))
                apply split_face (e 0 2 3)
                · intro h023
                  have h123 : (e 1 2 3 : ℕ) = 0 := zero_of_not_one (fun h123 => reject law 0 1 2 3 h012 h013 h023 h123 (Or.inl rfl))
                  have h235 : (e 2 3 5 : ℕ) = 1 := one_of_not_zero (fun h235 => reject law 0 2 3 5 h023 h025 h035 h235 (Or.inl rfl))
                  have h236 : (e 2 3 6 : ℕ) = 1 := one_of_not_zero (fun h236 => reject law 1 2 3 6 h123 h126 h136 h236 (Or.inl rfl))
                  exact reject law 2 3 5 6 h235 h236 h256 h356 (Or.inr rfl)
                · intro h023
                  have h234 : (e 2 3 4 : ℕ) = 0 := zero_of_not_one (fun h234 => reject law 0 2 3 4 h023 h024 h034 h234 (Or.inr rfl))
                  have h236 : (e 2 3 6 : ℕ) = 0 := zero_of_not_one (fun h236 => reject law 0 2 3 6 h023 h026 h036 h236 (Or.inr rfl))
                  exact reject law 2 3 4 6 h234 h236 h246 h346 (Or.inl rfl)
              · intro h013
                have h134 : (e 1 3 4 : ℕ) = 0 := zero_of_not_one (fun h134 => reject law 0 1 3 4 h013 h014 h034 h134 (Or.inr rfl))
                have h136 : (e 1 3 6 : ℕ) = 0 := zero_of_not_one (fun h136 => reject law 0 1 3 6 h013 h016 h036 h136 (Or.inr rfl))
                exact reject law 1 3 4 6 h134 h136 h146 h346 (Or.inl rfl)
            · intro h035
              apply split_face (e 0 1 3)
              · intro h013
                have h138 : (e 1 3 8 : ℕ) = 0 := zero_of_not_one (fun h138 => reject law 0 1 3 8 h013 h018 h038 h138 (Or.inl rfl))
                have h135 : (e 1 3 5 : ℕ) = 1 := one_of_not_zero (fun h135 => reject law 1 3 5 8 h135 h138 h158 h358 (Or.inl rfl))
                have h136 : (e 1 3 6 : ℕ) = 0 := zero_of_not_one (fun h136 => reject law 1 3 6 8 h136 h138 h168 h368 (Or.inl rfl))
                apply split_face (e 0 2 3)
                · intro h023
                  have h123 : (e 1 2 3 : ℕ) = 0 := zero_of_not_one (fun h123 => reject law 0 1 2 3 h012 h013 h023 h123 (Or.inl rfl))
                  have h235 : (e 2 3 5 : ℕ) = 1 := one_of_not_zero (fun h235 => reject law 1 2 3 5 h123 h125 h135 h235 (Or.inl rfl))
                  have h236 : (e 2 3 6 : ℕ) = 1 := one_of_not_zero (fun h236 => reject law 1 2 3 6 h123 h126 h136 h236 (Or.inl rfl))
                  exact reject law 2 3 5 6 h235 h236 h256 h356 (Or.inr rfl)
                · intro h023
                  have h234 : (e 2 3 4 : ℕ) = 0 := zero_of_not_one (fun h234 => reject law 0 2 3 4 h023 h024 h034 h234 (Or.inr rfl))
                  have h235 : (e 2 3 5 : ℕ) = 0 := zero_of_not_one (fun h235 => reject law 0 2 3 5 h023 h025 h035 h235 (Or.inr rfl))
                  exact reject law 2 3 4 5 h234 h235 h245 h345 (Or.inl rfl)
              · intro h013
                have h134 : (e 1 3 4 : ℕ) = 0 := zero_of_not_one (fun h134 => reject law 0 1 3 4 h013 h014 h034 h134 (Or.inr rfl))
                have h135 : (e 1 3 5 : ℕ) = 0 := zero_of_not_one (fun h135 => reject law 0 1 3 5 h013 h015 h035 h135 (Or.inr rfl))
                exact reject law 1 3 4 5 h134 h135 h145 h345 (Or.inl rfl)
        · intro h012
          have h124 : (e 1 2 4 : ℕ) = 0 := zero_of_not_one (fun h124 => reject law 0 1 2 4 h012 h014 h024 h124 (Or.inr rfl))
          have h128 : (e 1 2 8 : ℕ) = 1 := one_of_not_zero (fun h128 => reject law 0 1 2 8 h012 h018 h028 h128 (Or.inl rfl))
          exact reject law 1 2 4 8 h124 h128 h148 h248 (Or.inl rfl)

theorem excluded_11 (H : Graph) (law : W390LinkVC.CleanLaw (W390FaceLaw.bit H))
    (_fixed : HeavyFixed H)
    (r0 : rowMask (W390FaceLaw.bit H) 0 = 932)
    (r1 : rowMask (W390FaceLaw.bit H) 1 = 658)
    (r2 : rowMask (W390FaceLaw.bit H) 2 = 914)
    (r3 : rowMask (W390FaceLaw.bit H) 3 = 121) : False := by
  let e : Signal := W390FaceLaw.bit H
  have h045 : (e 0 4 5 : ℕ) = 0 := extract_bit e 0 0 r0
  have h046 : (e 0 4 6 : ℕ) = 0 := extract_bit e 0 1 r0
  have h047 : (e 0 4 7 : ℕ) = 1 := extract_bit e 0 2 r0
  have h048 : (e 0 4 8 : ℕ) = 0 := extract_bit e 0 3 r0
  have h057 : (e 0 5 7 : ℕ) = 1 := extract_bit e 0 5 r0
  have h058 : (e 0 5 8 : ℕ) = 0 := extract_bit e 0 6 r0
  have h067 : (e 0 6 7 : ℕ) = 1 := extract_bit e 0 7 r0
  have h068 : (e 0 6 8 : ℕ) = 1 := extract_bit e 0 8 r0
  have h078 : (e 0 7 8 : ℕ) = 1 := extract_bit e 0 9 r0
  have h145 : (e 1 4 5 : ℕ) = 0 := extract_bit e 1 0 r1
  have h146 : (e 1 4 6 : ℕ) = 1 := extract_bit e 1 1 r1
  have h147 : (e 1 4 7 : ℕ) = 0 := extract_bit e 1 2 r1
  have h148 : (e 1 4 8 : ℕ) = 0 := extract_bit e 1 3 r1
  have h156 : (e 1 5 6 : ℕ) = 1 := extract_bit e 1 4 r1
  have h157 : (e 1 5 7 : ℕ) = 0 := extract_bit e 1 5 r1
  have h167 : (e 1 6 7 : ℕ) = 1 := extract_bit e 1 7 r1
  have h168 : (e 1 6 8 : ℕ) = 0 := extract_bit e 1 8 r1
  have h178 : (e 1 7 8 : ℕ) = 1 := extract_bit e 1 9 r1
  have h245 : (e 2 4 5 : ℕ) = 0 := extract_bit e 2 0 r2
  have h246 : (e 2 4 6 : ℕ) = 1 := extract_bit e 2 1 r2
  have h247 : (e 2 4 7 : ℕ) = 0 := extract_bit e 2 2 r2
  have h248 : (e 2 4 8 : ℕ) = 0 := extract_bit e 2 3 r2
  have h256 : (e 2 5 6 : ℕ) = 1 := extract_bit e 2 4 r2
  have h267 : (e 2 6 7 : ℕ) = 1 := extract_bit e 2 7 r2
  have h268 : (e 2 6 8 : ℕ) = 1 := extract_bit e 2 8 r2
  have h278 : (e 2 7 8 : ℕ) = 1 := extract_bit e 2 9 r2
  have h345 : (e 3 4 5 : ℕ) = 1 := extract_bit e 3 0 r3
  have h346 : (e 3 4 6 : ℕ) = 0 := extract_bit e 3 1 r3
  have h347 : (e 3 4 7 : ℕ) = 0 := extract_bit e 3 2 r3
  have h356 : (e 3 5 6 : ℕ) = 1 := extract_bit e 3 4 r3
  have h357 : (e 3 5 7 : ℕ) = 1 := extract_bit e 3 5 r3
  have h358 : (e 3 5 8 : ℕ) = 1 := extract_bit e 3 6 r3
  have h367 : (e 3 6 7 : ℕ) = 0 := extract_bit e 3 7 r3
  have h368 : (e 3 6 8 : ℕ) = 0 := extract_bit e 3 8 r3
  apply split_face (e 0 1 4)
  · intro h014
    have h016 : (e 0 1 6 : ℕ) = 1 := one_of_not_zero (fun h016 => reject law 0 1 4 6 h014 h016 h046 h146 (Or.inl rfl))
    have h017 : (e 0 1 7 : ℕ) = 1 := one_of_not_zero (fun h017 => reject law 0 1 4 7 h014 h017 h047 h147 (Or.inl rfl))
    exact reject law 0 1 6 7 h016 h017 h067 h167 (Or.inr rfl)
  · intro h014
    have h015 : (e 0 1 5 : ℕ) = 1 := one_of_not_zero (fun h015 => reject law 0 1 4 5 h014 h015 h045 h145 (Or.inl rfl))
    have h018 : (e 0 1 8 : ℕ) = 1 := one_of_not_zero (fun h018 => reject law 0 1 4 8 h014 h018 h048 h148 (Or.inl rfl))
    have h017 : (e 0 1 7 : ℕ) = 0 := zero_of_not_one (fun h017 => reject law 0 1 7 8 h017 h018 h078 h178 (Or.inr rfl))
    apply split_face (e 0 1 6)
    · intro h016
      apply split_face (e 0 2 4)
      · intro h024
        have h026 : (e 0 2 6 : ℕ) = 1 := one_of_not_zero (fun h026 => reject law 0 2 4 6 h024 h026 h046 h246 (Or.inl rfl))
        have h027 : (e 0 2 7 : ℕ) = 1 := one_of_not_zero (fun h027 => reject law 0 2 4 7 h024 h027 h047 h247 (Or.inl rfl))
        exact reject law 0 2 6 7 h026 h027 h067 h267 (Or.inr rfl)
      · intro h024
        have h028 : (e 0 2 8 : ℕ) = 1 := one_of_not_zero (fun h028 => reject law 0 2 4 8 h024 h028 h048 h248 (Or.inl rfl))
        have h026 : (e 0 2 6 : ℕ) = 0 := zero_of_not_one (fun h026 => reject law 0 2 6 8 h026 h028 h068 h268 (Or.inr rfl))
        have h027 : (e 0 2 7 : ℕ) = 0 := zero_of_not_one (fun h027 => reject law 0 2 7 8 h027 h028 h078 h278 (Or.inr rfl))
        apply split_face (e 0 1 2)
        · intro h012
          have h126 : (e 1 2 6 : ℕ) = 0 := zero_of_not_one (fun h126 => reject law 0 1 2 6 h012 h016 h026 h126 (Or.inl rfl))
          have h127 : (e 1 2 7 : ℕ) = 0 := zero_of_not_one (fun h127 => reject law 0 1 2 7 h012 h017 h027 h127 (Or.inl rfl))
          have h124 : (e 1 2 4 : ℕ) = 0 := zero_of_not_one (fun h124 => reject law 1 2 4 7 h124 h127 h147 h247 (Or.inl rfl))
          have h128 : (e 1 2 8 : ℕ) = 0 := zero_of_not_one (fun h128 => reject law 1 2 4 8 h124 h128 h148 h248 (Or.inl rfl))
          exact reject law 1 2 6 8 h126 h128 h168 h268 (Or.inl rfl)
        · intro h012
          have h124 : (e 1 2 4 : ℕ) = 0 := zero_of_not_one (fun h124 => reject law 0 1 2 4 h012 h014 h024 h124 (Or.inr rfl))
          have h127 : (e 1 2 7 : ℕ) = 1 := one_of_not_zero (fun h127 => reject law 0 1 2 7 h012 h017 h027 h127 (Or.inl rfl))
          exact reject law 1 2 4 7 h124 h127 h147 h247 (Or.inl rfl)
    · intro h016
      apply split_face (e 0 2 4)
      · intro h024
        have h026 : (e 0 2 6 : ℕ) = 1 := one_of_not_zero (fun h026 => reject law 0 2 4 6 h024 h026 h046 h246 (Or.inl rfl))
        have h027 : (e 0 2 7 : ℕ) = 1 := one_of_not_zero (fun h027 => reject law 0 2 4 7 h024 h027 h047 h247 (Or.inl rfl))
        exact reject law 0 2 6 7 h026 h027 h067 h267 (Or.inr rfl)
      · intro h024
        have h025 : (e 0 2 5 : ℕ) = 1 := one_of_not_zero (fun h025 => reject law 0 2 4 5 h024 h025 h045 h245 (Or.inl rfl))
        have h028 : (e 0 2 8 : ℕ) = 1 := one_of_not_zero (fun h028 => reject law 0 2 4 8 h024 h028 h048 h248 (Or.inl rfl))
        have h026 : (e 0 2 6 : ℕ) = 0 := zero_of_not_one (fun h026 => reject law 0 2 6 8 h026 h028 h068 h268 (Or.inr rfl))
        have h027 : (e 0 2 7 : ℕ) = 0 := zero_of_not_one (fun h027 => reject law 0 2 7 8 h027 h028 h078 h278 (Or.inr rfl))
        apply split_face (e 0 1 2)
        · intro h012
          have h126 : (e 1 2 6 : ℕ) = 1 := one_of_not_zero (fun h126 => reject law 0 1 2 6 h012 h016 h026 h126 (Or.inl rfl))
          have h124 : (e 1 2 4 : ℕ) = 0 := zero_of_not_one (fun h124 => reject law 1 2 4 6 h124 h126 h146 h246 (Or.inr rfl))
          have h128 : (e 1 2 8 : ℕ) = 0 := zero_of_not_one (fun h128 => reject law 1 2 4 8 h124 h128 h148 h248 (Or.inl rfl))
          apply split_face (e 0 3 4)
          · intro h034
            have h035 : (e 0 3 5 : ℕ) = 1 := one_of_not_zero (fun h035 => reject law 0 3 4 5 h034 h035 h045 h345 (Or.inl rfl))
            have h037 : (e 0 3 7 : ℕ) = 1 := one_of_not_zero (fun h037 => reject law 0 3 4 7 h034 h037 h047 h347 (Or.inl rfl))
            exact reject law 0 3 5 7 h035 h037 h057 h357 (Or.inr rfl)
          · intro h034
            have h036 : (e 0 3 6 : ℕ) = 1 := one_of_not_zero (fun h036 => reject law 0 3 4 6 h034 h036 h046 h346 (Or.inl rfl))
            apply split_face (e 0 3 5)
            · intro h035
              have h038 : (e 0 3 8 : ℕ) = 1 := one_of_not_zero (fun h038 => reject law 0 3 5 8 h035 h038 h058 h358 (Or.inl rfl))
              apply split_face (e 0 1 3)
              · intro h013
                have h135 : (e 1 3 5 : ℕ) = 1 := one_of_not_zero (fun h135 => reject law 0 1 3 5 h013 h015 h035 h135 (Or.inl rfl))
                have h136 : (e 1 3 6 : ℕ) = 0 := zero_of_not_one (fun h136 => reject law 1 3 5 6 h135 h136 h156 h356 (Or.inr rfl))
                have h138 : (e 1 3 8 : ℕ) = 0 := zero_of_not_one (fun h138 => reject law 1 3 6 8 h136 h138 h168 h368 (Or.inl rfl))
                apply split_face (e 0 2 3)
                · intro h023
                  have h235 : (e 2 3 5 : ℕ) = 1 := one_of_not_zero (fun h235 => reject law 0 2 3 5 h023 h025 h035 h235 (Or.inl rfl))
                  have h236 : (e 2 3 6 : ℕ) = 1 := one_of_not_zero (fun h236 => reject law 0 2 3 6 h023 h026 h036 h236 (Or.inl rfl))
                  exact reject law 2 3 5 6 h235 h236 h256 h356 (Or.inr rfl)
                · intro h023
                  have h123 : (e 1 2 3 : ℕ) = 1 := one_of_not_zero (fun h123 => reject law 0 1 2 3 h012 h013 h023 h123 (Or.inl rfl))
                  have h238 : (e 2 3 8 : ℕ) = 0 := zero_of_not_one (fun h238 => reject law 0 2 3 8 h023 h028 h038 h238 (Or.inr rfl))
                  exact reject law 1 2 3 8 h123 h128 h138 h238 (Or.inl rfl)
              · intro h013
                have h134 : (e 1 3 4 : ℕ) = 0 := zero_of_not_one (fun h134 => reject law 0 1 3 4 h013 h014 h034 h134 (Or.inr rfl))
                have h136 : (e 1 3 6 : ℕ) = 0 := zero_of_not_one (fun h136 => reject law 0 1 3 6 h013 h016 h036 h136 (Or.inr rfl))
                exact reject law 1 3 4 6 h134 h136 h146 h346 (Or.inl rfl)
            · intro h035
              have h037 : (e 0 3 7 : ℕ) = 0 := zero_of_not_one (fun h037 => reject law 0 3 5 7 h035 h037 h057 h357 (Or.inr rfl))
              apply split_face (e 0 1 3)
              · intro h013
                have h137 : (e 1 3 7 : ℕ) = 0 := zero_of_not_one (fun h137 => reject law 0 1 3 7 h013 h017 h037 h137 (Or.inl rfl))
                have h135 : (e 1 3 5 : ℕ) = 1 := one_of_not_zero (fun h135 => reject law 1 3 5 7 h135 h137 h157 h357 (Or.inl rfl))
                have h136 : (e 1 3 6 : ℕ) = 1 := one_of_not_zero (fun h136 => reject law 1 3 6 7 h136 h137 h167 h367 (Or.inl rfl))
                exact reject law 1 3 5 6 h135 h136 h156 h356 (Or.inr rfl)
              · intro h013
                have h134 : (e 1 3 4 : ℕ) = 0 := zero_of_not_one (fun h134 => reject law 0 1 3 4 h013 h014 h034 h134 (Or.inr rfl))
                have h135 : (e 1 3 5 : ℕ) = 0 := zero_of_not_one (fun h135 => reject law 0 1 3 5 h013 h015 h035 h135 (Or.inr rfl))
                exact reject law 1 3 4 5 h134 h135 h145 h345 (Or.inl rfl)
        · intro h012
          have h124 : (e 1 2 4 : ℕ) = 0 := zero_of_not_one (fun h124 => reject law 0 1 2 4 h012 h014 h024 h124 (Or.inr rfl))
          have h127 : (e 1 2 7 : ℕ) = 1 := one_of_not_zero (fun h127 => reject law 0 1 2 7 h012 h017 h027 h127 (Or.inl rfl))
          exact reject law 1 2 4 7 h124 h127 h147 h247 (Or.inl rfl)

end W390WeightedBoundary
