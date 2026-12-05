import QuotientCheck

/-! Every triangle in a four-regular square-free graph realizes the nine-vertex
partial graph at row 22 of the compact certificate. -/

namespace W141

open SimpleGraph

def triangleNineEdges : Edges :=
  [(0,1), (0,2), (0,3), (0,4), (1,2), (1,5), (1,6), (2,7), (2,8)]

private theorem two_fresh_at_triangle {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (base : List V) (nd : base.Nodup) (u : V)
    (old : (base.filter (fun w => decide (G.Adj u w))).length = 2)
    (quartic : G.degree u = 4) :
    ∃ x y, [x,y].Nodup ∧ ∀ z ∈ [x,y], G.Adj u z ∧ z ∉ base := by
  obtain ⟨fresh, distinct, members, count, _⟩ := name_new_neighbors G base nd u
  rw [old, quartic] at count
  have len : fresh.length = 2 := by omega
  rcases fresh with _ | ⟨x, rest⟩
  · simp at len
  rcases rest with _ | ⟨y, rest⟩
  · simp at len
  have empty : rest = [] := by
    have zero : rest.length = 0 := by
      simp only [List.length_cons] at len
      omega
    simpa using zero
  subst rest
  exact ⟨x, y, (List.nodup_append.mp distinct).2.1, fun z hz => (members z).mp hz⟩

private theorem extend_distinct {V : Type*} {s t : List V} (hs : s.Nodup) (ht : t.Nodup)
    (fresh : ∀ x ∈ t, x ∉ s) : (s ++ t).Nodup := by
  exact List.nodup_append.mpr ⟨hs, ht, fun a ha b hb eq => fresh b hb (eq ▸ ha)⟩

theorem realizes_triangle_nine {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (regular : ∀ x, G.degree x = 4) (square : ¬ cycleGraph 4 ⊑ G)
    {a b c : V} (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c) :
    ∃ xs, Realizes G xs a 9 triangleNineEdges := by
  classical
  let base := [a,b,c]
  have baseND : base.Nodup := by simp [base, ab.ne, ac.ne, bc.ne]
  obtain ⟨a0,a1,ad,ha⟩ := two_fresh_at_triangle G base baseND a (by simp [base, ab, ac]) (regular a)
  obtain ⟨b0,b1,bd,hb⟩ := two_fresh_at_triangle G base baseND b (by simp [base, ab.symm, bc]) (regular b)
  obtain ⟨c0,c1,cd,hc⟩ := two_fresh_at_triangle G base baseND c (by simp [base, ac.symm, bc.symm]) (regular c)
  have separate {p q r : V} (pr : G.Adj p r) (qr : G.Adj q r) (pq : p ≠ q) (hr : r ∈ base)
      {s t : List V} (left : ∀ z ∈ s, G.Adj p z ∧ z ∉ base)
      (right : ∀ z ∈ t, G.Adj q z ∧ z ∉ base) {x : V} (hx : x ∈ s) (hy : x ∈ t) : False := by
    have rx : r ≠ x := fun eq => (left x hx).2 (eq ▸ hr)
    exact square (OMA.R_Erdos64_erdos_64_R4.square_of_four
      pr qr.symm (right x hy).1 (left x hx).1.symm pq rx)
  have nad := extend_distinct baseND ad (fun x hx => (ha x hx).2)
  have nab := extend_distinct nad bd (by
    intro x hx hold
    rcases List.mem_append.mp hold with h | h
    · exact (hb x hx).2 h
    · exact separate ac bc ab.ne (by simp [base]) ha hb h hx)
  have nall := extend_distinct nab cd (by
    intro x hx hold
    rcases List.mem_append.mp hold with prior | h
    · rcases List.mem_append.mp prior with h | h
      · exact (hc x hx).2 h
      · exact separate ab bc.symm ac.ne (by simp [base]) ha hc h hx
    · exact separate ab.symm ac.symm bc.ne (by simp [base]) hb hc h hx)
  refine ⟨[a,b,c,a0,a1,b0,b1,c0,c1], rfl, nall, ?_⟩
  intro e he
  simp only [triangleNineEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, ab⟩
  · exact ⟨by decide, by decide, ac⟩
  · exact ⟨by decide, by decide, (ha a0 (by simp)).1⟩
  · exact ⟨by decide, by decide, (ha a1 (by simp)).1⟩
  · exact ⟨by decide, by decide, bc⟩
  · exact ⟨by decide, by decide, (hb b0 (by simp)).1⟩
  · exact ⟨by decide, by decide, (hb b1 (by simp)).1⟩
  · exact ⟨by decide, by decide, (hc c0 (by simp)).1⟩
  · exact ⟨by decide, by decide, (hc c1 (by simp)).1⟩

theorem quotient_from_triangle {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (regular : ∀ x, G.degree x = 4) (order : Fintype.card V ≤ 20)
    (square : ¬ cycleGraph 4 ⊑ G) (eight : ¬ cycleGraph 8 ⊑ G)
    (db : ℕ → QuotientRow) (total root : ℕ) (within : root < total)
    (size : (db root).order = 9) (edges : (db root).edges = triangleNineEdges)
    (checked : ∀ i : Fin total, quotientOK db i = true)
    {a b c : V} (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c) : False := by
  obtain ⟨xs, realization⟩ := realizes_triangle_nine G regular square ab ac bc
  apply quotient_sound G regular order square eight db total checked a root within xs
  simpa only [size, edges] using realization

end W141
