import SignedDirichletAlgebra

namespace EuclideanMidpointRigidity.Jet
set_option maxHeartbeats 1000000

private theorem composition_data (n k : Nat) (ds : List Nat)
    (h : ds ∈ compositions n k) :
    ds.length = k ∧ ds.sum = n ∧ ∀ j ∈ ds, 0 < j := by
  induction k generalizing n ds with
  | zero =>
    by_cases hn : n = 0
    · subst n
      simp [compositions] at h
      subst ds
      simp
    · simp [compositions, hn] at h
  | succ k ih =>
    simp only [compositions, List.mem_flatMap, List.mem_map, List.mem_range] at h
    obtain ⟨i, hi, rest, hr, rfl⟩ := h
    obtain ⟨hlen, hsum, hpos⟩ := ih _ _ hr
    refine ⟨by simp [hlen], ?_, ?_⟩
    · simp only [List.sum_cons, hsum]
      omega
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · omega
      · exact hpos j hj

private theorem length_le_positive_sum (ds : List Nat) (hpos : ∀ j ∈ ds, 0 < j) :
    ds.length ≤ ds.sum := by
  induction ds with
  | nil => simp
  | cons a ds ih =>
    have ha := hpos a (List.mem_cons_self ..)
    have h := ih (fun j hj ↦ hpos j (List.mem_cons_of_mem _ hj))
    simp only [List.length_cons, List.sum_cons]
    omega

private theorem member_le_nat_sum (ds : List Nat) (j : Nat) (hj : j ∈ ds) :
    j ≤ ds.sum := by
  induction ds with
  | nil => simp at hj
  | cons a ds ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp hj with rfl | h
    · omega
    · have := ih h
      omega

theorem positive_composition_member_lt (n s : Nat) (ds : List Nat)
    (hds : ds ∈ compositions n (s+2)) (j : Nat) (hj : j ∈ ds) : j < n := by
  obtain ⟨hl, hs, hp⟩ := composition_data _ _ _ hds
  cases ds with
  | nil => simp at hj
  | cons a ds =>
    have ha := hp a (List.mem_cons_self ..)
    have htail := length_le_positive_sum ds (fun i hi ↦ hp i (List.mem_cons_of_mem _ hi))
    simp only [List.length_cons] at hl
    simp only [List.sum_cons] at hs
    rcases List.mem_cons.mp hj with rfl | hj
    · omega
    · have := member_le_nat_sum ds j hj
      omega


private theorem flatMap_agree {α β : Type} (xs : List α) (f g : α → List β)
    (agree : ∀ a ∈ xs, f a = g a) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.flatMap_cons]
    rw [agree a (List.mem_cons_self ..), ih (fun j hj ↦ agree j (List.mem_cons_of_mem _ hj))]

theorem forcing_agrees_below (σ : Rat) (p q : List TimePolynomial) (n : Nat)
    (agree : ∀ j < n, p[j]? = q[j]?) : forcing σ p n = forcing σ q n := by
  unfold forcing
  apply congrArg collect
  apply flatMap_agree
  intro s _
  apply flatMap_agree
  intro ds hds
  have hget (j : Nat) (hj : j ∈ ds) : (p[j]?).getD [] = (q[j]?).getD [] :=
    congrArg (fun e : Option TimePolynomial ↦ e.getD [])
      (agree j (positive_composition_member_lt n s ds hds j hj))
  have hpos : (ds.take s).map (fun j ↦ (p[j]?).getD []) =
      (ds.take s).map (fun j ↦ (q[j]?).getD []) :=
    List.map_congr_left (fun j hj ↦ hget j (List.mem_of_mem_take hj))
  dsimp only
  rw [hpos]
  generalize hd : ds.drop s = tail
  cases tail with
  | nil => rfl
  | cons i tail =>
    cases tail with
    | nil => rfl
    | cons j tail =>
      cases tail with
      | cons k rest => rfl
      | nil =>
        have hi : i ∈ ds.drop s := by rw [hd]; simp
        have hj : j ∈ ds.drop s := by rw [hd]; simp
        dsimp only
        rw [hget i (List.mem_of_mem_drop hi), hget j (List.mem_of_mem_drop hj)]

theorem forcing_on_prefix (σ : Rat) (initial later : List TimePolynomial) (n : Nat)
    (hn : n ≤ initial.length) :
    forcing σ (initial ++ later) n = forcing σ initial n := by
  apply forcing_agrees_below
  intro j hj
  exact List.getElem?_append_left (Nat.lt_of_lt_of_le hj hn)

#print axioms forcing_on_prefix

end EuclideanMidpointRigidity.Jet
