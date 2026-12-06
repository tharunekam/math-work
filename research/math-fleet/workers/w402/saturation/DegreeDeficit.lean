import DegreeBudget

namespace W402.DegreeDeficit

open SimpleGraph

/-- Count the missing units of degree below three. -/
def deficit {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ∑ v, (3 - G.degree v)

theorem count_low_vertices {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (Finset.univ.filter (fun v => G.degree v < 3)).card ≤ deficit G := by
  classical
  let marked := Finset.univ.filter (fun v => G.degree v < 3)
  change marked.card ≤ ∑ v, (3 - G.degree v)
  calc
    marked.card = ∑ _v ∈ marked, 1 := by simp
    _ ≤ ∑ v ∈ marked, (3 - G.degree v) := by
      apply Finset.sum_le_sum
      intro v hv
      have small := (Finset.mem_filter.mp hv).2
      omega
    _ ≤ ∑ v, (3 - G.degree v) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

/-- Sum over the vertices retained after deleting one vertex. -/
private theorem sum_without {V : Type*} [Fintype V] [DecidableEq V] (z : V) (f : V → ℕ) :
    (∑ u : {v : V // v ≠ z}, f u.val) + f z = ∑ v, f v := by
  have restricted := Finset.sum_subtype (p := fun v : V => v ≠ z) (F := inferInstance) (Finset.univ.erase z)
    (fun v => by simp) f
  rw [← restricted]
  exact Finset.sum_erase_add Finset.univ f (Finset.mem_univ z)

/-- Deleting a vertex of degree zero or one strictly improves the total deficiency. -/
theorem delete_low_vertex {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (z : V) (low : G.degree z ≤ 1) :
    deficit (G.induce {v | v ≠ z}) + 1 ≤ deficit G := by
  classical
  let s : Set V := {v | v ≠ z}
  let H := G.induce s
  have point (u : s) : 3 - H.degree u ≤ (3 - G.degree u.val) + (if G.Adj z u.val then 1 else 0) := by
    have loss := W402.EdgeMinimal.degreeLoss G s u
    have omitted : G.neighborFinset u.val \ s.toFinset = if G.Adj z u.val then {z} else ∅ := by
      ext v
      by_cases same : v = z
      · subst v
        by_cases edge : G.Adj z u.val
        · simp [s, edge, edge.symm]
        · have rev : ¬ G.Adj u.val z := fun he => edge he.symm
          simp [s, edge, rev]
      · by_cases edge : G.Adj z u.val <;> simp [s, edge, same]
    rw [omitted] at loss
    change 3 - (G.induce s).degree u ≤ _
    by_cases edge : G.Adj z u.val <;> simp [edge] at loss ⊢ <;> omega
  have summed := Finset.sum_le_sum (s := Finset.univ) (fun u _ => point u)
  rw [Finset.sum_add_distrib] at summed
  have total := sum_without z (fun v => 3 - G.degree v)
  have incident := sum_without z (fun v => if G.Adj z v then 1 else 0)
  have totalNeighbors : (∑ v, if G.Adj z v then 1 else 0) = G.degree z := by
    classical
    have eq : Finset.univ.filter (fun v => G.Adj z v) = G.neighborFinset z := by
      ext v
      simp
    calc
      (∑ v, if G.Adj z v then 1 else 0) = ∑ _v ∈ Finset.univ.filter (fun v => G.Adj z v), 1 := by
        rw [Finset.sum_filter]
      _ = (G.neighborFinset z).card := by simp [eq]
      _ = G.degree z := G.card_neighborFinset_eq_degree z
  rw [totalNeighbors] at incident
  simp only [G.loopless.irrefl z, if_false, Nat.add_zero] at incident
  change (∑ u : s, (3 - H.degree u)) + 1 ≤ ∑ v, (3 - G.degree v)
  omega

/-- Four missing degree units leave a nonempty 2-core on every graph of order at least three.
The proof records the actual graph copy, the remaining budget, and both order bounds. -/
theorem exists_core (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (many : 3 ≤ Fintype.card V) (small : deficit G ≤ 4) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj),
      3 ≤ Fintype.card W ∧ Fintype.card W ≤ Fintype.card V ∧
      H ⊑ G ∧ (∀ w, 2 ≤ H.degree w) ∧ deficit H ≤ deficit G := by
  suffices allOrders : ∀ (n : ℕ) (X : Type) [Fintype X] (J : SimpleGraph X) [DecidableRel J.Adj],
      Fintype.card X = n → 3 ≤ Fintype.card X → deficit J ≤ 4 →
      ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj),
        3 ≤ Fintype.card W ∧ Fintype.card W ≤ Fintype.card X ∧
        H ⊑ J ∧ (∀ w, 2 ≤ H.degree w) ∧ deficit H ≤ deficit J by
    exact allOrders _ V G rfl many small
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X _ J _ order enough budget
    classical
    by_cases floor : ∀ x, 2 ≤ J.degree x
    · exact ⟨X, inferInstance, J, inferInstance, enough, le_rfl, .refl J, floor, le_rfl⟩
    push Not at floor
    obtain ⟨z, low⟩ := floor
    let s : Set X := {x | x ≠ z}
    let K := J.induce s
    have count : Fintype.card s + 1 = Fintype.card X := by
      change Fintype.card {x : X // x ≠ z} + 1 = Fintype.card X
      simpa using sum_without z (fun _ => 1)
    have improve : deficit K + 1 ≤ deficit J := delete_low_vertex J z (by omega)
    have remain : 3 ≤ Fintype.card s := by
      by_contra short
      have two : Fintype.card s = 2 := by omega
      have pay (u : s) : 2 ≤ 3 - K.degree u := by
        have degree := K.degree_lt_card_verts u
        omega
      have impossible : 4 ≤ deficit K := by
        calc
          4 = ∑ _u : s, 2 := by simp [two]
          _ ≤ deficit K := Finset.sum_le_sum (fun u _ => pay u)
      omega
    obtain ⟨W, fw, H, dh, hm, hc, copy, degrees, savings⟩ :=
      ih (Fintype.card s) (by omega) s K rfl remain (by omega)
    exact ⟨W, fw, H, dh, hm, by omega, copy.trans ⟨SimpleGraph.Copy.induce J s⟩, degrees, by omega⟩

#print axioms exists_core
#print axioms count_low_vertices
#print axioms delete_low_vertex

end W402.DegreeDeficit
