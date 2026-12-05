import TwoUniversalLines

open Finset

namespace Erdos19Packing

/-- Lines through a point that meet a transverse set inject into that set. -/
private theorem pencil_le_transversal {n : ℕ}
    (S : Finset (Finset (Fin n))) (v : Fin n) (T : Finset (Fin n))
    (hv : v ∉ T) (hcenter : ∀ A ∈ S, v ∈ A)
    (hmeet : ∀ A ∈ S, (T ∩ A).Nonempty)
    (hlin : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).card ≤ 1) :
    S.card ≤ T.card := by
  classical
  let pick (A : Finset (Fin n)) := if h : A ∈ S then (hmeet A h).choose else v
  have picked (A) (hA : A ∈ S) : pick A ∈ T ∧ pick A ∈ A := by
    simpa only [pick, dif_pos hA, mem_inter] using (hmeet A hA).choose_spec
  apply card_le_card_of_injOn pick
  · intro A hA
    exact (picked A hA).1
  · intro A hA B hB heq
    by_contra hne
    have hxy : v ≠ pick A := fun h => hv (h.symm ▸ (picked A hA).1)
    have hboth : ({v, pick A} : Finset (Fin n)) ⊆ A ∩ B := by
      rw [insert_subset_iff, singleton_subset_iff]
      exact ⟨mem_inter.mpr ⟨hcenter A hA, hcenter B hB⟩,
        mem_inter.mpr ⟨(picked A hA).2, heq.symm ▸ (picked B hB).2⟩⟩
    have h := (card_le_card hboth).trans (hlin A hA B hB hne)
    simp [card_pair hxy] at h

/-- More than n linear lines of rank at least two cannot all go through one point. -/
private theorem exists_avoiding {n : ℕ} (W : Finset (Finset (Fin n)))
    (hrank : ∀ A ∈ W, 2 ≤ A.card)
    (hlin : ∀ A ∈ W, ∀ B ∈ W, A ≠ B → (A ∩ B).card ≤ 1)
    (hbig : n < W.card) (v : Fin n) : ∃ B ∈ W, v ∉ B := by
  classical
  by_contra! hall
  let T : Finset (Fin n) := univ.erase v
  have hv : v ∉ T := by simp [T]
  have meet (A) (hA : A ∈ W) : (T ∩ A).Nonempty := by
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (A.erase v).card by
      rw [card_erase_of_mem (hall A hA)]
      have := hrank A hA
      omega)
    exact ⟨x, mem_inter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ _⟩,
      mem_of_mem_erase hx⟩⟩
  have bound := (pencil_le_transversal W v T hv hall meet hlin).trans (card_le_univ T)
  have : W.card ≤ n := by simpa using bound
  omega

/-- A nonpencil pairwise-intersecting family of uniform linear lines has at most
r(r-1)+1 members. Count the lines through each point of one fixed line. -/
private theorem nonpencil_bound {n r : ℕ} (I : Finset (Finset (Fin n)))
    (hunif : ∀ A ∈ I, A.card = r)
    (hlin : ∀ A ∈ I, ∀ B ∈ I, A ≠ B → (A ∩ B).card ≤ 1)
    (hinter : ∀ A ∈ I, ∀ B ∈ I, A ≠ B → (A ∩ B).Nonempty)
    (hmiss : ∀ v : Fin n, ∃ B ∈ I, v ∉ B) :
    I.card ≤ r * (r - 1) + 1 := by
  classical
  by_cases he : I = ∅
  · simp [he]
  obtain ⟨A, hA⟩ := nonempty_iff_ne_empty.mpr he
  have degree (v : Fin n) : (I.filter (fun B => v ∈ B)).card ≤ r := by
    obtain ⟨T, hT, hv⟩ := hmiss v
    have bound := pencil_le_transversal (I.filter (fun B => v ∈ B)) v T hv
      (fun _ h => (mem_filter.mp h).2)
      (fun B hB => hinter T hT B (mem_filter.mp hB).1 (by
        intro h
        exact hv (h.symm ▸ (mem_filter.mp hB).2)))
      (fun B hB C hC => hlin B (mem_filter.mp hB).1 C (mem_filter.mp hC).1)
    simpa only [hunif T hT] using bound
  let F (v : Fin n) := (I.erase A).filter fun B => v ∈ B
  have cover : I.erase A ⊆ A.biUnion F := by
    intro B hB
    obtain ⟨v, hv⟩ := hinter A hA B (mem_of_mem_erase hB) (mem_erase.mp hB).1.symm
    exact mem_biUnion.mpr ⟨v, (mem_inter.mp hv).1, mem_filter.mpr ⟨hB, (mem_inter.mp hv).2⟩⟩
  have localBound (v : Fin n) (hv : v ∈ A) : (F v).card ≤ r - 1 := by
    have eqn : F v = (I.filter fun B => v ∈ B).erase A := by
      ext B
      simp only [F, mem_filter, mem_erase]
      tauto
    rw [eqn, card_erase_of_mem (mem_filter.mpr ⟨hA, hv⟩)]
    have := degree v
    omega
  have count : (I.erase A).card ≤ r * (r - 1) := by
    calc
      (I.erase A).card ≤ (A.biUnion F).card := card_le_card cover
      _ ≤ ∑ v ∈ A, (F v).card := card_biUnion_le
      _ ≤ ∑ _v ∈ A, (r - 1) := sum_le_sum localBound
      _ = r * (r - 1) := by simp [hunif A hA]
  rw [card_erase_of_mem hA] at count
  omega

/-- A family larger than both the pencil and nonpencil bounds has two
disjoint lines. Applied to unique blockers, these give different mobile holes. -/
theorem disjoint_above_clique_bounds {n r : ℕ} (I : Finset (Finset (Fin n)))
    (hr : 2 ≤ r) (size : ∀ A ∈ I, A.card = r)
    (linear : ∀ A ∈ I, ∀ B ∈ I, A ≠ B → (A ∩ B).card ≤ 1)
    (abovePencil : (n - 1) / (r - 1) < I.card)
    (aboveNonpencil : r * (r - 1) + 1 < I.card) :
    ∃ A ∈ I, ∃ B ∈ I, A ≠ B ∧ Disjoint A B := by
  classical
  by_contra! allMeet
  have misses (v : Fin n) : ∃ C ∈ I, v ∉ C := by
    by_contra! center
    have whole : I.filter (fun C => v ∈ C) = I :=
      filter_eq_self.mpr center
    have bound := pencil_degree_bound I hr (fun C hC => (size C hC).ge) linear v
    rw [whole] at bound
    omega
  have bound := nonpencil_bound I size linear (fun A hA B hB ne =>
    not_disjoint_iff_nonempty_inter.mp (allMeet A hA B hB ne)) misses
  omega

/-- In a deficient packing, U consists of uncovered lines meeting all of W,
where W is the union of U and the leaders. For every intersecting subfamily I
of W containing U, a large U rules out the pencil exception. -/
theorem clique_extension_bound {n r : ℕ} (W U I : Finset (Finset (Fin n)))
    (hr : 2 ≤ r) (hunif : ∀ A ∈ W, A.card = r)
    (hlin : ∀ A ∈ W, ∀ B ∈ W, A ≠ B → (A ∩ B).card ≤ 1)
    (hbig : n < W.card) (hUI : U ⊆ I) (hIW : I ⊆ W)
    (huniversal : ∀ A ∈ W, ∀ B ∈ U, A ≠ B → (A ∩ B).Nonempty)
    (hinter : ∀ A ∈ I, ∀ B ∈ I, A ≠ B → (A ∩ B).Nonempty) :
    U.card ≤ r ∨ I.card ≤ r * (r - 1) + 1 := by
  classical
  by_cases hsmall : U.card ≤ r
  · exact Or.inl hsmall
  right
  apply nonpencil_bound I (fun A hA => hunif A (hIW hA))
    (fun A hA B hB => hlin A (hIW hA) B (hIW hB)) hinter
  intro v
  by_contra! hall
  obtain ⟨T, hT, hv⟩ := exists_avoiding W (fun A hA => by rw [hunif A hA]; exact hr) hlin hbig v
  have center (A) (hA : A ∈ U) : v ∈ A := hall A (hUI hA)
  have bound := pencil_le_transversal U v T hv center
    (fun A hA => huniversal T hT A hA (by
      intro eqn
      exact hv (eqn.symm ▸ center A hA)))
    (fun A hA B hB => hlin A (hIW (hUI hA)) B (hIW (hUI hB)))
  exact hsmall (by simpa only [hunif T hT] using bound)

/-- Summing the bound on an intersecting extension over every pencil of
leaders bounds their total incidence count. Here V is the set of leaders. -/
theorem leader_incidence_bound {n r : ℕ} (U V : Finset (Finset (Fin n)))
    (hr : 2 ≤ r) (hunif : ∀ A ∈ U ∪ V, A.card = r)
    (hlin : ∀ A ∈ U ∪ V, ∀ B ∈ U ∪ V, A ≠ B → (A ∩ B).card ≤ 1)
    (hbig : n < (U ∪ V).card) (hdisj : Disjoint U V)
    (huniversal : ∀ A ∈ U ∪ V, ∀ B ∈ U, A ≠ B → (A ∩ B).Nonempty)
    (hsize : r < U.card) :
    n * U.card + V.card * r ≤ n * (r * (r - 1) + 1) := by
  classical
  let pencil (v : Fin n) := V.filter (fun A => v ∈ A)
  have each (v : Fin n) : U.card + (pencil v).card ≤ r * (r - 1) + 1 := by
    have pSub : pencil v ⊆ V := filter_subset _ _
    have subset : U ∪ pencil v ⊆ U ∪ V := by
      intro A hA
      rcases mem_union.mp hA with hu | hp
      · exact mem_union_left V hu
      · exact mem_union_right U (pSub hp)
    have hits : ∀ A ∈ U ∪ pencil v, ∀ B ∈ U ∪ pencil v, A ≠ B → (A ∩ B).Nonempty := by
      intro A hA B hB hne
      rcases mem_union.mp hB with hBU | hBP
      · exact huniversal A (subset hA) B hBU hne
      rcases mem_union.mp hA with hAU | hAP
      · simpa only [inter_comm B A] using huniversal B (subset hB) A hAU hne.symm
      · exact ⟨v, mem_inter.mpr ⟨(mem_filter.mp hAP).2, (mem_filter.mp hBP).2⟩⟩
    have bound := clique_extension_bound (U ∪ V) U (U ∪ pencil v) hr hunif hlin hbig
      (fun _ h => mem_union_left (pencil v) h) subset huniversal hits
    have hd : Disjoint U (pencil v) := disjoint_left.mpr (fun _ hu hp =>
      disjoint_left.mp hdisj hu (pSub hp))
    simpa only [card_union_of_disjoint hd] using bound.resolve_left hsize.not_ge
  have incidences : V.card * r = ∑ v : Fin n, (pencil v).card := by
    calc
      V.card * r = ∑ _A ∈ V, r := by simp
      _ = ∑ A ∈ V, ∑ v : Fin n, if v ∈ A then 1 else 0 := by
        apply sum_congr rfl
        intro A hA
        rw [sum_boole]
        simp [hunif A (mem_union_right U hA)]
      _ = ∑ v : Fin n, ∑ A ∈ V, if v ∈ A then 1 else 0 := sum_comm
      _ = ∑ v : Fin n, (pencil v).card := by
        apply sum_congr rfl
        intro v _
        simp [sum_boole, pencil]
  have pooled := sum_le_sum (s := (univ : Finset (Fin n))) (fun v _ => each v)
  simpa [sum_add_distrib, nsmul_eq_mul, ← incidences, Nat.mul_add] using pooled


/-- A large family of minimum-rank mobile lines through the neighborhood of
X either contains a disjoint pair or lies in one pencil with X. Lines of K
outside this family may have arbitrary rank. -/
theorem disjoint_or_common_pencil {n t : ℕ} (K U : Finset (Finset (Fin n)))
    {X : Finset (Fin n)} (hX : X ∈ K) (rankX : X.card = t) (ht : 0 < t)
    (sub : U ⊆ K.erase X) (rankU : ∀ Y ∈ U, Y.card = t)
    (hits : ∀ Y ∈ U, (X ∩ Y).Nonempty)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (large : t * t ≤ U.card) :
    (∃ A ∈ U, ∃ B ∈ U, A ≠ B ∧ Disjoint A B) ∨
      ∃ p ∈ X, ∀ Y ∈ U, p ∈ Y := by
  classical
  by_cases pair : ∃ A ∈ U, ∃ B ∈ U, A ≠ B ∧ Disjoint A B
  · exact Or.inl pair
  right
  by_contra! noCenter
  have inK (A : Finset (Fin n)) (hA : A ∈ insert X U) : A ∈ K := by
    rcases mem_insert.mp hA with rfl | hA
    · exact hX
    · exact mem_of_mem_erase (sub hA)
  have uniform (A : Finset (Fin n)) (hA : A ∈ insert X U) : A.card = t := by
    rcases mem_insert.mp hA with rfl | hA
    · exact rankX
    · exact rankU A hA
  have intersect (A : Finset (Fin n)) (hA : A ∈ insert X U)
      (B : Finset (Fin n)) (hB : B ∈ insert X U) (ne : A ≠ B) : (A ∩ B).Nonempty := by
    by_cases aEq : A = X
    · have bU := (mem_insert.mp hB).resolve_left (fun bEq => ne (aEq.trans bEq.symm))
      rw [aEq]
      exact hits B bU
    have aU := (mem_insert.mp hA).resolve_left aEq
    by_cases bEq : B = X
    · rw [bEq, inter_comm]
      exact hits A aU
    have bU := (mem_insert.mp hB).resolve_left bEq
    exact not_disjoint_iff_nonempty_inter.mp (fun hd => pair ⟨A,aU,B,bU,ne,hd⟩)
  have miss (p : Fin n) : ∃ A ∈ insert X U, p ∉ A := by
    by_cases hp : p ∈ X
    · obtain ⟨Y,hY,hpY⟩ := noCenter p hp
      exact ⟨Y, mem_insert_of_mem hY, hpY⟩
    · exact ⟨X, mem_insert_self _ _, hp⟩
  have bound := nonpencil_bound (insert X U) uniform
    (fun A hA B hB => linear A (inK A hA) B (inK B hB)) intersect miss
  have fresh : X ∉ U := fun h => notMem_erase X K (sub h)
  rw [card_insert_of_notMem fresh, Nat.mul_sub, Nat.mul_one] at bound
  have pos := Nat.mul_pos ht ht
  omega

end Erdos19Packing
