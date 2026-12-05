import SharpWitness90

/-- A constructive lower bound for the 4-term progression problem on [1,90]. -/
theorem FourAP90.sharp_list :
    ∃ S : List Nat, S.Nodup ∧ S.length = 40 ∧
      (∀ x ∈ S, 1 ≤ x ∧ x ≤ 90) ∧
      (∀ a d : Nat, 0 < d →
        ¬(a ∈ S ∧ a + d ∈ S ∧ a + 2*d ∈ S ∧ a + 3*d ∈ S)) :=
  ⟨FourAP90.points, FourAP90.points_nodup, FourAP90.points_length,
    fun _ h => FourAP90.points_bounds h, FourAP90.points_free⟩

#print axioms FourAP90.sharp_list
