import OMAReductions.R_Erdos711_erdos_711_parts_i_R3_H2_R1

/-!
Each disjoint block contributes enough neighbors to meet a reciprocal
fraction of the demand. Summing over all blocks gives Hall's condition. -/

-- Credit: @tharunekam

theorem OMA.solution : OMA.R_Erdos711_erdos_711_parts_i_R3_H2_R1.H1 := by
  intro n t ht N block apart localMass
  classical
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp
  intro D
  let V (b : Fin t) := (D.biUnion N) ∩ block b
  have count (A : Finset (Fin t)) :
      A.card * D.card ≤ t * (A.biUnion V).card := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert b A hb ih =>
      have disj : Disjoint (V b) (A.biUnion V) := by
        apply Finset.disjoint_left.mpr
        intro x hx hu
        obtain ⟨c, hc, hy⟩ := Finset.mem_biUnion.mp hu
        have diff : b ≠ c := fun eq => hb (eq ▸ hc)
        exact Finset.disjoint_left.mp (apart b c diff)
          (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2
      rw [Finset.card_insert_of_notMem hb, Nat.succ_mul, Finset.biUnion_insert,
        Finset.card_union_of_disjoint disj, Nat.mul_add]
      calc
        _ ≤ t * (A.biUnion V).card + t * (V b).card := Nat.add_le_add ih (localMass D b)
        _ = _ := Nat.add_comm _ _
  have total := count Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at total
  have first : D.card ≤ (Finset.univ.biUnion V).card :=
    Nat.le_of_mul_le_mul_left total ht
  apply first.trans (Finset.card_le_card ?_)
  intro x hx
  obtain ⟨b, _, hv⟩ := Finset.mem_biUnion.mp hx
  exact (Finset.mem_inter.mp hv).1
