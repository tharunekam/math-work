namespace MathFleetColorCover

universe u_rec

/-- Orders of bases plus their own independent-cover costs at the specified palette size. -/
def baseCosts (r : ℕ) : Set ℕ :=
  {m | ∃ n : ℕ, ∃ F : SimpleGraph (Fin n),
    F.CliqueFree 3 ∧ F.chromaticNumber = (r : ℕ∞) ∧ m = n + tau F r}

/-- Every positive chromatic number occurs in a finite triangle-free graph on a standard
finite vertex type. -/
theorem exact_orders_nonempty (d : ℕ) :
    ({n : ℕ | ∃ F : SimpleGraph (Fin n),
      F.CliqueFree 3 ∧ F.chromaticNumber = ((d + 1 : ℕ) : ℕ∞)} : Set ℕ).Nonempty := by
  classical
  induction d with
  | zero =>
    refine ⟨1, ⊥, SimpleGraph.cliqueFree_bot (by decide), ?_⟩
    simpa using (SimpleGraph.chromaticNumber_bot (V := Fin 1))
  | succ d ih =>
    obtain ⟨n, F, htri, hχ⟩ := ih
    let I (v : Fin n) := F.neighborSet v
    let E := extension F I
    have hEtri : E.CliqueFree 3 :=
      cliqueFree_three F I htri (fun v => F.isIndepSet_neighborSet_of_triangleFree htri v)
    have hEχ : E.chromaticNumber = ((d + 1 : ℕ) : ℕ∞) + 1 :=
      full_neighborhood_extension F (Nat.succ_pos d) hχ
    let m := Fintype.card (Fin n ⊕ Option (Fin n))
    let H : SimpleGraph (Fin m) := E.overFin (n := m) rfl
    let e : E ≃g H := E.overFinIso (n := m) rfl
    refine ⟨m, H, SimpleGraph.CliqueFree.comap e.symm.isContained hEtri, ?_⟩
    simpa only [Nat.succ_eq_add_one, Nat.cast_add_one] using
      (SimpleGraph.chromaticNumber_congr e).symm.trans hEχ

/-- In every positive palette size, some finite base contributes its order and cover cost. -/
theorem baseCosts_nonempty (d : ℕ) : (baseCosts (d + 1)).Nonempty := by
  obtain ⟨n, F, htri, hχ⟩ := exact_orders_nonempty d
  exact ⟨n + tau F (d + 1), n, F, htri, hχ, rfl⟩

/-- The triangle-free property passes to the base outside the closed neighborhood. -/
theorem baseAt_cliqueFree_three {X : Type u_rec} (G : SimpleGraph X)
    (a : X) (htri : G.CliqueFree 3) : (baseAt G a).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := SimpleGraph.is3Clique_iff.mp hs
  exact htri {x.val, y.val, z.val}
    (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hxz, hyz⟩)

/-- Relabel any finite exact-chromatic base onto a standard vertex type and transport an
actual optimal cover. Its order and cover cost bound the cost minimum. -/
theorem baseCost_min_le_card_add_tau {X : Type u_rec} [Fintype X]
    (G : SimpleGraph X) (htri : G.CliqueFree 3) {r : ℕ}
    (hχ : G.chromaticNumber = (r : ℕ∞)) :
    sInf (baseCosts r) ≤ Fintype.card X + tau G r := by
  classical
  let n := Fintype.card X
  let H : SimpleGraph (Fin n) := G.overFin (n := n) rfl
  let e : G ≃g H := G.overFinIso (n := n) rfl
  have hHtri : H.CliqueFree 3 := SimpleGraph.CliqueFree.comap e.symm.isContained htri
  have hHχ : H.chromaticNumber = (r : ℕ∞) :=
    (SimpleGraph.chromaticNumber_congr e).symm.trans hχ
  obtain ⟨I, hI, hc⟩ := tau_attained G htri hχ
  have htau : tau H r ≤ tau G r :=
    tau_le_of_cover H (fun j => {y : Fin n | e.symm y ∈ I j})
      (independent_cover_iso e I hI) (covers_iso e I hc)
  have hcost : n + tau H r ∈ baseCosts r := ⟨n, H, hHtri, hHχ, rfl⟩
  exact (Nat.sInf_le hcost).trans (Nat.add_le_add_left htau n)

/-- Extending an optimal base gives the forward inequality for the two literal minima. -/
theorem order_min_le_one_add_baseCost_min (k : ℕ) :
    sInf {n : ℕ | ∃ H : SimpleGraph (Fin n), H.CliqueFree 3 ∧
      H.chromaticNumber = ((k + 1 : ℕ) : ℕ∞) + 1} ≤ 1 + sInf (baseCosts (k + 1)) := by
  obtain ⟨n, F, htri, hχ, hcost⟩ := Nat.sInf_mem (baseCosts_nonempty k)
  have h := minimum_order_le_card_add_tau F htri (Nat.succ_pos k) hχ
  rw [Fintype.card_fin] at h
  calc
    _ ≤ n + tau F (k + 1) + 1 := h
    _ = 1 + sInf (baseCosts (k + 1)) := by rw [hcost, Nat.add_comm 1]

/-- Decompose a graph attaining the order minimum at any of its vertices. -/
theorem one_add_baseCost_min_le_order_min (k : ℕ) (hk : 0 < k) :
    1 + sInf (baseCosts (k + 1)) ≤
      sInf {n : ℕ | ∃ H : SimpleGraph (Fin n), H.CliqueFree 3 ∧
        H.chromaticNumber = ((k + 1 : ℕ) : ℕ∞) + 1} := by
  classical
  let orders : Set ℕ := {n | ∃ H : SimpleGraph (Fin n), H.CliqueFree 3 ∧
    H.chromaticNumber = ((k + 1 : ℕ) : ℕ∞) + 1}
  let M := sInf orders
  have hnonempty : orders.Nonempty := by
    obtain ⟨n, H, hT, hχ⟩ := exact_orders_nonempty (k + 1)
    refine ⟨n, H, hT, ?_⟩
    simpa only [Nat.cast_add_one] using hχ
  obtain ⟨G, htri, hχ⟩ : ∃ G : SimpleGraph (Fin M), G.CliqueFree 3 ∧
      G.chromaticNumber = ((k + 1 : ℕ) : ℕ∞) + 1 := Nat.sInf_mem hnonempty
  have hcount : (k + 1) + 1 ≤ M := by
    have h := G.colorable_of_fintype.chromaticNumber_le
    rw [hχ, Fintype.card_fin, ← Nat.cast_add_one, Nat.cast_le] at h
    exact h
  let a : Fin M := ⟨0, by omega⟩
  letI : Fintype (OriginalAt G a) := Fintype.ofFinite _
  letI : Fintype (CloneAt G a) := Fintype.ofFinite _
  have hncol : ¬ G.Colorable (k + 1) :=
    (SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mp hχ).2
  have horder : Fintype.card (Fin M) = sInf orders := Fintype.card_fin M
  have hbaseχ : (baseAt G a).chromaticNumber = ((k + 1 : ℕ) : ℕ∞) := by
    simpa only [Nat.cast_add_one] using
      base_chromaticNumber_eq_of_literal_minimum G a hk htri hncol horder
  have hcost := baseCost_min_le_card_add_tau (baseAt G a) (baseAt_cliqueFree_three G a htri) hbaseχ
  have htau := tau_base_le_card G a htri hncol
  have hsplit := card_decomposition G a
  rw [Fintype.card_fin] at hsplit
  change 1 + sInf (baseCosts (k + 1)) ≤ M
  omega

/-- At every base chromatic number at least two, the next minimum order equals one plus
the minimum, over the same triangle-free bases, of base order plus independent-cover cost. -/
theorem minimum_cover_recurrence (k : ℕ) (hk : 0 < k) :
    sInf {n : ℕ | ∃ H : SimpleGraph (Fin n), H.CliqueFree 3 ∧
      H.chromaticNumber = ((k + 1 : ℕ) : ℕ∞) + 1} = 1 + sInf (baseCosts (k + 1)) :=
  le_antisymm (order_min_le_one_add_baseCost_min k) (one_add_baseCost_min_le_order_min k hk)

end MathFleetColorCover
