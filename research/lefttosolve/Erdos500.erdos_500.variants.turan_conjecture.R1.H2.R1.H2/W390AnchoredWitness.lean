import W390CleanFacts
import W390FaceLaw
import W390SingleFour

/-! A nine-vertex tetrahedron-free three-graph with one single-edge quartet.
Every clean repair changes a triple containing at least two of the vertices
4, 5, 6, 7, 8. Each finite implication below cites its four vertices. -/

namespace W390AnchoredWitness

abbrev Vertex := Fin 9
abbrev Graph := Finset (Finset Vertex)

def triple (a b c : Vertex) : Finset Vertex := {a,b,c}
def heavy : Finset Vertex := {4,5,6,7,8}
def exceptional : Finset Vertex := {0,1,2,3}

def witness : Graph :=
  {triple 0 1 2, triple 0 1 4, triple 0 1 5, triple 0 1 7, triple 0 1 8,
   triple 0 2 4, triple 0 2 5, triple 0 2 7, triple 0 2 8, triple 0 3 4,
   triple 0 3 5, triple 0 3 6, triple 0 4 7, triple 0 4 8, triple 0 5 7,
   triple 0 5 8, triple 0 6 7, triple 0 6 8, triple 1 2 6, triple 1 3 4,
   triple 1 3 6, triple 1 3 7, triple 1 3 8, triple 1 4 6, triple 1 5 6,
   triple 1 6 7, triple 1 7 8, triple 2 3 4, triple 2 3 6, triple 2 3 7,
   triple 2 3 8, triple 2 4 6, triple 2 5 6, triple 2 6 7, triple 2 6 8,
   triple 2 7 8, triple 3 4 5, triple 3 4 8, triple 3 5 6, triple 3 5 7,
   triple 3 5 8, triple 4 6 8, triple 4 7 8, triple 5 6 8, triple 5 7 8}

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem witness_card : witness.card = 45 := by decide +kernel

theorem witness_uniform : witness ⊆ Finset.univ.powersetCard 3 := by decide +kernel

private def completeFours : Finset (Finset Vertex) :=
  (Finset.univ.powersetCard 4).filter (fun T => T.powersetCard 3 ⊆ witness)

theorem witness_free : ¬ witness.ContainsCompleteHypergraph 3 4 := by
  rintro ⟨S, hS, all⟩
  have present : S ∈ completeFours := Finset.mem_filter.mpr
    ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩, all⟩
  have empty : completeFours = ∅ := by decide +kernel
  rw [empty] at present
  exact Finset.notMem_empty _ present

theorem witness_singleFour : W390.singleFour witness = {exceptional} := by decide +kernel

private theorem reject {e : Vertex → Vertex → Vertex → Fin 2}
    (law : W390LinkVC.CleanLaw e) (a b c d : Vertex) {w x y z : ℕ}
    (hw : (e a b c : ℕ) = w) (hx : (e a b d : ℕ) = x)
    (hy : (e a c d : ℕ) = y) (hz : (e b c d : ℕ) = z)
    (bad : w+x+y+z = 1 ∨ w+x+y+z = 4) : False := by
  have legal := law a b c d
  rw [hw, hx, hy, hz] at legal
  exact bad.elim legal.1 legal.2

private theorem zero_of_not_one {b : Fin 2} (h : (b : ℕ) = 1 → False) : (b : ℕ) = 0 := by
  have hb := b.isLt
  omega

private theorem one_of_not_zero {b : Fin 2} (h : (b : ℕ) = 0 → False) : (b : ℕ) = 1 := by
  have hb := b.isLt
  omega

private theorem split_face (b : Fin 2) (z : (b : ℕ) = 0 → False)
    (o : (b : ℕ) = 1 → False) : False := o (one_of_not_zero z)

private theorem no_extension (e : Vertex → Vertex → Vertex → Fin 2) (law : W390LinkVC.CleanLaw e)
    (fixed : ∀ a b c : Vertex, 2 ≤ (triple a b c ∩ heavy).card →
      (e a b c : ℕ) = (W390FaceLaw.bit witness a b c : ℕ)) : False := by
  have h045 : (e 0 4 5 : ℕ) = 0 := (fixed 0 4 5 (by decide)).trans (by decide +kernel)
  have h046 : (e 0 4 6 : ℕ) = 0 := (fixed 0 4 6 (by decide)).trans (by decide +kernel)
  have h047 : (e 0 4 7 : ℕ) = 1 := (fixed 0 4 7 (by decide)).trans (by decide +kernel)
  have h048 : (e 0 4 8 : ℕ) = 1 := (fixed 0 4 8 (by decide)).trans (by decide +kernel)
  have h057 : (e 0 5 7 : ℕ) = 1 := (fixed 0 5 7 (by decide)).trans (by decide +kernel)
  have h067 : (e 0 6 7 : ℕ) = 1 := (fixed 0 6 7 (by decide)).trans (by decide +kernel)
  have h068 : (e 0 6 8 : ℕ) = 1 := (fixed 0 6 8 (by decide)).trans (by decide +kernel)
  have h078 : (e 0 7 8 : ℕ) = 0 := (fixed 0 7 8 (by decide)).trans (by decide +kernel)
  have h145 : (e 1 4 5 : ℕ) = 0 := (fixed 1 4 5 (by decide)).trans (by decide +kernel)
  have h146 : (e 1 4 6 : ℕ) = 1 := (fixed 1 4 6 (by decide)).trans (by decide +kernel)
  have h147 : (e 1 4 7 : ℕ) = 0 := (fixed 1 4 7 (by decide)).trans (by decide +kernel)
  have h148 : (e 1 4 8 : ℕ) = 0 := (fixed 1 4 8 (by decide)).trans (by decide +kernel)
  have h156 : (e 1 5 6 : ℕ) = 1 := (fixed 1 5 6 (by decide)).trans (by decide +kernel)
  have h157 : (e 1 5 7 : ℕ) = 0 := (fixed 1 5 7 (by decide)).trans (by decide +kernel)
  have h167 : (e 1 6 7 : ℕ) = 1 := (fixed 1 6 7 (by decide)).trans (by decide +kernel)
  have h168 : (e 1 6 8 : ℕ) = 0 := (fixed 1 6 8 (by decide)).trans (by decide +kernel)
  have h178 : (e 1 7 8 : ℕ) = 1 := (fixed 1 7 8 (by decide)).trans (by decide +kernel)
  have h245 : (e 2 4 5 : ℕ) = 0 := (fixed 2 4 5 (by decide)).trans (by decide +kernel)
  have h246 : (e 2 4 6 : ℕ) = 1 := (fixed 2 4 6 (by decide)).trans (by decide +kernel)
  have h247 : (e 2 4 7 : ℕ) = 0 := (fixed 2 4 7 (by decide)).trans (by decide +kernel)
  have h248 : (e 2 4 8 : ℕ) = 0 := (fixed 2 4 8 (by decide)).trans (by decide +kernel)
  have h267 : (e 2 6 7 : ℕ) = 1 := (fixed 2 6 7 (by decide)).trans (by decide +kernel)
  have h268 : (e 2 6 8 : ℕ) = 1 := (fixed 2 6 8 (by decide)).trans (by decide +kernel)
  have h278 : (e 2 7 8 : ℕ) = 1 := (fixed 2 7 8 (by decide)).trans (by decide +kernel)
  have h345 : (e 3 4 5 : ℕ) = 1 := (fixed 3 4 5 (by decide)).trans (by decide +kernel)
  have h346 : (e 3 4 6 : ℕ) = 0 := (fixed 3 4 6 (by decide)).trans (by decide +kernel)
  have h347 : (e 3 4 7 : ℕ) = 0 := (fixed 3 4 7 (by decide)).trans (by decide +kernel)
  have h348 : (e 3 4 8 : ℕ) = 1 := (fixed 3 4 8 (by decide)).trans (by decide +kernel)
  have h356 : (e 3 5 6 : ℕ) = 1 := (fixed 3 5 6 (by decide)).trans (by decide +kernel)
  have h357 : (e 3 5 7 : ℕ) = 1 := (fixed 3 5 7 (by decide)).trans (by decide +kernel)
  have h367 : (e 3 6 7 : ℕ) = 0 := (fixed 3 6 7 (by decide)).trans (by decide +kernel)
  have h378 : (e 3 7 8 : ℕ) = 0 := (fixed 3 7 8 (by decide)).trans (by decide +kernel)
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

/-- In every clean uniform repair there is a changed triple with two or three
heavy vertices. The union here is the symmetric difference of the edge sets. -/
theorem boundary_edit (H : Graph) (hH : H ⊆ Finset.univ.powersetCard 3)
    (hc : W390Structure.Clean H) :
    ∃ t ∈ (witness \ H) ∪ (H \ witness), 2 ≤ (t ∩ heavy).card := by
  by_contra none
  have law : W390LinkVC.CleanLaw (W390FaceLaw.bit H) :=
    W390FaceLaw.law_of_clean_samples H hH Finset.univ
      ((W390Clone.cleanOn_univ_iff H hH).2 hc) (fun v : Vertex => v) (Finset.mem_univ)
  apply no_extension (W390FaceLaw.bit H) law
  intro a b c h
  have hn : triple a b c ∉ (witness \ H) ∪ (H \ witness) :=
    fun ht => none ⟨triple a b c, ht, h⟩
  have same : triple a b c ∈ H ↔ triple a b c ∈ witness := by
    simp only [Finset.mem_union, Finset.mem_sdiff, not_or] at hn
    tauto
  change (if triple a b c ∈ H then (1 : Fin 2) else 0).val =
    (if triple a b c ∈ witness then (1 : Fin 2) else 0).val
  simp only [same]

end W390AnchoredWitness
