import OrderDefinition

namespace W68RegularOrder

open SimpleGraph

private theorem degree_ncard {V : Type*} (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] : G.degree v = (G.neighborSet v).ncard :=
  (G.card_neighborSet_eq_degree v).symm.trans (Set.fintypeCard_eq_ncard (s := G.neighborSet v))

/-- A four-cycle in a disjoint sum stays in the summand containing its initial vertex. -/
private theorem cycle_on_left {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : (cycleGraph 4).Copy (G ⊕g H)) (v : V) (hv : f 0 = Sum.inl v) :
    (cycleGraph 4).IsContained G := by
  classical
  have lift (i : Fin 4) : ∃ u : V, f i = Sum.inl u := by
    cases he : f i with
    | inl u => exact ⟨u, rfl⟩
    | inr w =>
      have p : (G ⊕g H).Reachable (f 0) (f i) :=
        (cycleGraph_preconnected (n := 4) 0 i).map f.toHom
      rw [hv, he] at p
      exact (not_reachable_sum_inl_inr v w p).elim
  choose g hg using lift
  let hom : cycleGraph 4 →g G := {
    toFun := g
    map_rel' := by
      intro i j hij
      have h : (G ⊕g H).Adj (f i) (f j) := f.toHom.map_rel hij
      rw [hg i, hg j] at h
      exact sum_adj_inl.mp h }
  refine ⟨hom.toCopy ?_⟩
  intro i j h
  change g i = g j at h
  apply f.injective
  change f i = f j
  rw [hg i, hg j, h]

private theorem free_sum {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : ¬ (cycleGraph 4).IsContained G) (hH : ¬ (cycleGraph 4).IsContained H) :
    ¬ (cycleGraph 4).IsContained (G ⊕g H) := by
  rintro ⟨f⟩
  cases he : f 0 with
  | inl v => exact hG (cycle_on_left f v he)
  | inr w =>
    let swap : G ⊕g H ≃g H ⊕g G := SimpleGraph.Iso.sumComm
    apply hH (cycle_on_left (swap.toCopy.comp f) w ?_)
    change swap (f 0) = Sum.inl w
    exact congrArg (fun z => swap z) he

/-- Disjoint union adds vertex counts at fixed degree. -/
theorem hasOrder_add {k m n : ℕ} (hm : HasOrder k m) (hn : HasOrder k n) :
    HasOrder k (m + n) := by
  classical
  obtain ⟨G, hG, hGfree⟩ := hm
  obtain ⟨H, hH, hHfree⟩ := hn
  let e : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv
  let iso := SimpleGraph.Iso.map e (G ⊕g H)
  refine ⟨(G ⊕g H).map e, ?_, ?_⟩
  · intro _ x
    obtain ⟨v, rfl⟩ := iso.surjective x
    rw [iso.degree_eq]
    cases v with
    | inl a =>
      rw [degree_ncard, neighborSet_sum_inl, Set.ncard_image_of_injective _ Sum.inl_injective]
      exact (degree_ncard G a).symm.trans (hG a)
    | inr b =>
      rw [degree_ncard, neighborSet_sum_inr, Set.ncard_image_of_injective _ Sum.inr_injective]
      exact (degree_ncard H b).symm.trans (hH b)
  · intro h
    exact free_sum hGfree hHfree ((isContained_congr_right iso).mpr h)

/-- A positive initial interval of length `d` generates every order at least `d`. -/
theorem hasOrder_of_band {k d : ℕ} (hd : 0 < d)
    (band : ∀ n, d ≤ n → n < 2 * d → HasOrder k n) :
    ∀ n, d ≤ n → HasOrder k n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h : n < 2 * d
    · exact band n hn h
    · have left := band d (Nat.le_refl d) (by omega)
      have right := ih (n - d) (by omega) (by omega)
      have split : d + (n - d) = n := by omega
      simpa only [split] using hasOrder_add left right

end W68RegularOrder
