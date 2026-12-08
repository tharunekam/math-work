module

public import ExteriorGraphTransfer

public section

namespace Erdos552.ExteriorGraph

variable {p s q : Nat}

private theorem no_walk_count (F : Family p s q) {a b : Vertex p s}
    (no : ¬ ∃ z, F.adjacent a z = true ∧ F.adjacent b z = true) : walks F a b = 0 := by
  have zero (v : Vertex p s) : (F.adjacent a v).toNat*(F.adjacent v b).toNat = 0 := by
    by_cases av : F.adjacent a v = true
    · have vb : F.adjacent v b = false := Bool.eq_false_iff.mpr (fun e => no ⟨v,av,(F.symmetric b v).trans e⟩)
      simp [vb]
    · simp [Bool.eq_false_iff.mpr av]
  unfold walks
  rw [sum_congr (fun i => zero (.inl i)),sum_congr (fun x => zero (.inr x)),sum_const,sum_const]
  omega

private theorem diagonal_walks (F : Family p s q) (i : Fin (4*p)) : walks F (.inl i) (.inl i) = q+3 := by
  have back (v : Vertex p s) : (F.adjacent (.inl i) v).toNat*(F.adjacent v (.inl i)).toNat =
      (F.adjacent (.inl i) v).toNat := by
    rw [F.symmetric v (.inl i)]
    cases F.adjacent (.inl i) v <;> decide
  unfold walks
  rw [sum_congr (fun j => back (.inl j)),sum_congr (fun x => back (.inr x))]
  exact F.degree i

private def leftNeighbor (j : Fin 4) : Fin 4 := if j.val%2=0 then 1 else 0
private def rightNeighbor (j : Fin 4) : Fin 4 := if j.val%2=0 then 3 else 2
private theorem square_labels : ∀ j : Fin 4,
    leftNeighbor j ≠ j ∧ rightNeighbor j ≠ j ∧ leftNeighbor j ≠ rightNeighbor j ∧
      ∀ k : Fin 4, (j.val%2 ≠ k.val%2 ↔ k=leftNeighbor j ∨ k=rightNeighbor j) := by decide

private theorem weighted_delta {n : Nat} (a : Fin n) (k : Nat) :
    finiteSum (fun v => if v=a then k else 0) = k := by
  calc _ = finiteSum (fun v => k*(if v=a then 1 else 0)) := by
         apply sum_congr
         intro v
         by_cases e : v=a <;> simp [e]
       _ = k := by rw [sum_scale,sum_delta,Nat.mul_one]

/-- Sum of the entire row of the host square over its core endpoints.
The actual leave has exactly two missing off-diagonal walks in this row. -/
theorem core_walk_row (F : Family p s q) (u : Fin (4*p)) :
    finiteSum (fun v : Fin (4*p) => walks F (.inl u) (.inl v)) = 4*p+q := by
  classical
  obtain ⟨i,j,cover⟩ := F.cover u
  let l := F.label i (leftNeighbor j)
  let r := F.label i (rightNeighbor j)
  have sl := square_labels j
  have lu : l ≠ u := fun e => sl.1 (F.injective i (e.trans cover.symm))
  have ru : r ≠ u := fun e => sl.2.1 (F.injective i (e.trans cover.symm))
  have lr : l ≠ r := fun e => sl.2.2.1 (F.injective i e)
  have zero (v : Fin (4*p)) (ne : v ≠ u) :
      (¬ ∃ z, F.adjacent (.inl u) z = true ∧ F.adjacent (.inl v) z = true) ↔ v=l ∨ v=r := by
    have neq : (Sum.inl (F.label i j) : Vertex p s) ≠ .inl v := by
      intro eq
      exact ne ((Sum.inl.inj eq).symm.trans cover)
    have closure := F.leave i j (.inl v) neq
    change (¬∃ z, F.adjacent (.inl (F.label i j)) z = true ∧ F.adjacent (.inl v) z = true) ↔
      ∃ k : Fin 4, (Sum.inl v : Vertex p s) = .inl (F.label i k) ∧ j.val%2 ≠ k.val%2 at closure
    rw [cover] at closure
    rw [closure]
    constructor
    · rintro ⟨k,e,h⟩
      rcases (sl.2.2.2 k).mp h with rfl | rfl
      · exact Or.inl (Sum.inl.inj e)
      · exact Or.inr (Sum.inl.inj e)
    · rintro (rfl | rfl)
      · exact ⟨leftNeighbor j,rfl,(sl.2.2.2 _).mpr (Or.inl rfl)⟩
      · exact ⟨rightNeighbor j,rfl,(sl.2.2.2 _).mpr (Or.inr rfl)⟩
  have count (v : Fin (4*p)) : walks F (.inl u) (.inl v) + (if v=l then 1 else 0) +
      (if v=r then 1 else 0) = 1+(if v=u then q+2 else 0) := by
    by_cases vu : v=u
    · subst v
      simp [diagonal_walks,Ne.symm lu,Ne.symm ru]; omega
    by_cases vl : v=l
    · subst v
      have z := no_walk_count F ((zero l vu).mpr (Or.inl rfl))
      simp [z,lr,vu]
    by_cases vr : v=r
    · subst v
      have z := no_walk_count F ((zero r vu).mpr (Or.inr rfl))
      simp [z,vl,vu]
    have common : ∃ z, F.adjacent (.inl u) z=true ∧ F.adjacent (.inl v) z=true := by
      apply Classical.byContradiction
      intro no
      rcases (zero v vu).mp no with e | e
      · exact vl e
      · exact vr e
    have neq : (Sum.inl u : Vertex p s) ≠ .inl v := fun e => vu (Sum.inl.inj e).symm
    simp [unique_walk_count F neq common,vl,vr,vu]
  have total := sum_congr count
  rw [sum_add,sum_add,sum_add,sum_delta,sum_delta,sum_const,weighted_delta] at total
  omega

/-- The core–exterior incidence times the exterior degree vector is the
constant 4p−(q²+q+1), proved by counting walks in the actual host. -/
theorem core_times_exterior_degree (F : Family p s q) (u : Fin (4*p)) :
    finiteSum (fun w => crossAdj F u w * coreNeighbors F w) + (q*q+q+1) = 4*p := by
  have counts := core_walk_row F u
  change finiteSum (fun v => finiteSum (fun z => coreAdj F u z * coreAdj F z v) +
    finiteSum (fun z => crossAdj F u z * (F.adjacent (.inr z) (.inl v)).toNat)) = 4*p+q at counts
  rw [sum_add,sum_swap] at counts
  have inside : finiteSum (fun z => finiteSum (fun v => coreAdj F u z * coreAdj F z v)) = (q+1)^2 := by
    calc _ = finiteSum (fun z => (q+1)*coreAdj F u z) := by
           apply sum_congr
           intro z
           rw [sum_scale,core_degree,Nat.mul_comm]
         _ = _ := by rw [sum_scale,core_degree]; grind only
  have outside : finiteSum (fun v => finiteSum (fun z => crossAdj F u z * (F.adjacent (.inr z) (.inl v)).toNat)) =
      finiteSum (fun z => crossAdj F u z * coreNeighbors F z) := by
    rw [sum_swap]
    apply sum_congr
    intro z
    calc _ = finiteSum (fun v => crossAdj F u z * crossAdj F v z) := by
           apply sum_congr
           intro v
           rw [F.symmetric (.inr z) (.inl v)]; rfl
         _ = _ := sum_scale _ _
  rw [inside,outside] at counts
  have id : (q+1)^2 = q*q+2*q+1 := by grind only
  omega

/-- Entrywise Bk = λ·1 with λ = 4p−q²−q−1. -/
theorem incidence_times_degree (F : Family p s q) (u : Fin (4*p)) :
    finiteSum (fun w => crossAdj F u w * coreNeighbors F w) = 4*p-(q*q+q+1) := by
  have eq := core_times_exterior_degree F u
  omega

/-- Squared norm of the exterior core degree vector. -/
theorem exterior_degree_norm (F : Family p s q) :
    finiteSum (fun w => (coreNeighbors F w)^2) = (4*p)*(4*p-(q*q+q+1)) := by
  have total := sum_congr (incidence_times_degree F)
  rw [sum_swap,sum_const] at total
  have eq (w : Fin s) : finiteSum (fun u => crossAdj F u w * coreNeighbors F w) = (coreNeighbors F w)^2 := by
    calc _ = finiteSum (fun u => coreNeighbors F w * crossAdj F u w) := sum_congr (fun _ => Nat.mul_comm ..)
         _ = _ := by rw [sum_scale]; change coreNeighbors F w * coreNeighbors F w = _; grind only
  rwa [sum_congr eq] at total

/-- The full transferred quadratic form ⟨k,Ek⟩ is determined by p and q. -/
theorem exterior_quadratic_form (F : Family p s q) :
    finiteSum (fun w => coreNeighbors F w * exteriorApply F (coreNeighbors F) w) +
      (q+1)*(4*p)*(4*p-(q*q+q+1)) = 32*p^2 := by
  have h := neighbor_energy F
  rw [exterior_degree_norm] at h
  simpa only [Nat.mul_assoc] using h

end Erdos552.ExteriorGraph

#print axioms Erdos552.ExteriorGraph.core_walk_row
#print axioms Erdos552.ExteriorGraph.core_times_exterior_degree
#print axioms Erdos552.ExteriorGraph.exterior_degree_norm
#print axioms Erdos552.ExteriorGraph.exterior_quadratic_form

#print axioms Erdos552.ExteriorGraph.incidence_times_degree
