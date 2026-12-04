namespace MathFleetCanonicalVega

open scoped Classical

def graph : SimpleGraph MathFleetVegaStructure.V where
  Adj := MathFleetVegaStructure.adj
  symm := ⟨fun x y h => (MathFleetVegaStructure.adj_symmetric x y).mp h⟩
  loopless := ⟨fun x h => MathFleetVegaStructure.adj_triangle_free x x x h h h⟩

instance : DecidableRel graph.Adj := by
  change DecidableRel MathFleetVegaStructure.adj
  infer_instance

def H1 : Prop :=
  let V := Fin 8 ⊕ Fin 8
  let adj : V → V → Prop := fun x y =>
    match x, y with
    | Sum.inl p, Sum.inl q =>
      3 ≤ (q.val + 8 - p.val) % 8 ∧ (q.val + 8 - p.val) % 8 ≤ 5
    | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
      ((t.val = 0 ∨ t.val = 3) ∧ p.val < 3) ∨
      ((t.val = 4 ∨ t.val = 1) ∧ 3 ≤ p.val ∧ p.val < 6) ∨
      ((t.val = 2 ∨ t.val = 5) ∧ 6 ≤ p.val)
    | Sum.inr t₁, Sum.inr t₂ =>
      (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
      (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
      (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
      (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
      (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))
  let Q : (V → ℝ) → ℝ := fun f =>
    ∑ x, ∑ y, if adj x y then f x * f y else 0
  let choose : (V → ℝ) → Finset V → V → (V → ℝ) :=
    fun w I j z => if z ∈ I then w z else if z = j then 1 / 2 - ∑ x ∈ I, w x else 0
  ∀ w : V → ℝ,
    (∀ z, 0 ≤ w z) → (∑ z, w z) = 1 →
    0 < w (Sum.inr 0) + w (Sum.inr 1) →
    0 < w (Sum.inr 3) + w (Sum.inr 4) →
    0 < w (Sum.inr 1) + w (Sum.inr 6) →
    0 < w (Sum.inr 4) + w (Sum.inr 7) →
    w (Sum.inr 0) + w (Sum.inr 2) + w (Sum.inr 4) + w (Sum.inr 7) ≤
      w (Sum.inr 1) + w (Sum.inr 3) + w (Sum.inr 5) + w (Sum.inr 6) →
    4 < 25 * Q w →
    (∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) → (∑ z ∈ I, w z) < 2 / 5) →
    (∀ (I : Finset V) (j : V), j ∉ I →
      (∑ z ∈ I, w z) ≤ 1 / 2 → 1 / 2 - (∑ z ∈ I, w z) ≤ w j →
      2 < 25 * (Q (choose w I j) + Q (fun z => w z - choose w I j z))) →
    ((∑ p : Fin 8, w (Sum.inl p)) ≤ 1 / 2) →
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ z ∈ I, w z) ≤ 1 / 2 ∧ 1 / 2 - (∑ z ∈ I, w z) ≤ w j ∧
      25 * Q (choose w I j) ≤ 1

def Residual : Prop :=
  let V := Fin 8 ⊕ Fin 8
  let adj : V → V → Prop := fun x y =>
    match x, y with
    | Sum.inl p, Sum.inl q =>
      3 ≤ (q.val + 8 - p.val) % 8 ∧ (q.val + 8 - p.val) % 8 ≤ 5
    | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
      ((t.val = 0 ∨ t.val = 3) ∧ p.val < 3) ∨
      ((t.val = 4 ∨ t.val = 1) ∧ 3 ≤ p.val ∧ p.val < 6) ∨
      ((t.val = 2 ∨ t.val = 5) ∧ 6 ≤ p.val)
    | Sum.inr t₁, Sum.inr t₂ =>
      (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
      (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
      (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
      (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
      (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))
  let Q : (V → ℝ) → ℝ := fun f =>
    ∑ x, ∑ y, if adj x y then f x * f y else 0
  let choose : (V → ℝ) → Finset V → V → (V → ℝ) :=
    fun w I j z => if z ∈ I then w z else if z = j then 1 / 2 - ∑ x ∈ I, w x else 0
  ∀ w : V → ℝ,
    (∀ z, 0 ≤ w z) → (∑ z, w z) = 1 →
    0 < w (Sum.inr 0) + w (Sum.inr 1) →
    0 < w (Sum.inr 3) + w (Sum.inr 4) →
    0 < w (Sum.inr 1) + w (Sum.inr 6) →
    0 < w (Sum.inr 4) + w (Sum.inr 7) →
    w (Sum.inr 0) + w (Sum.inr 2) + w (Sum.inr 4) + w (Sum.inr 7) ≤
      w (Sum.inr 1) + w (Sum.inr 3) + w (Sum.inr 5) + w (Sum.inr 6) →
    4 < 25 * Q w →
    (∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) → (∑ z ∈ I, w z) < 2 / 5) →
    (∀ (I : Finset V) (j : V), j ∉ I →
      (∑ z ∈ I, w z) ≤ 1 / 2 → 1 / 2 - (∑ z ∈ I, w z) ≤ w j →
      2 < 25 * (Q (choose w I j) + Q (fun z => w z - choose w I j z))) →
    ((∑ p : Fin 8, w (Sum.inl p)) ≤ 1 / 2) →
    (¬ ∀ v : V, MathFleetVegaStructure.degree w v ≤ 13601 / 40000) →
    (∀ v : V, w v < 17 / 80) →
    (∀ c : Fin 5 → V, (∀ i j, graph.Adj (c i) (c j) ↔ MathFleetC5Incidence.cycAdj i j) →
      2 / 5 < 13 * (∑ v ∈ MathFleetC5Incidence.bad graph.Adj c, w v) +
        6 * (∑ v ∈ MathFleetC5Incidence.extraTwins graph.Adj c, w v)) →
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ z ∈ I, w z) ≤ 1 / 2 ∧ 1 / 2 - (∑ z ∈ I, w z) ≤ w j ∧
      25 * Q (choose w I j) ≤ 1

theorem shift_mask_energy (w : MathFleetVegaStructure.V → ℝ) (I : Finset MathFleetVegaStructure.V)
    (j : MathFleetVegaStructure.V) :
    MathFleetVegaCap.Q (MathFleetVegaCap.choose w I j) = MathFleetVegaStructure.Q (MathFleetVegaStructure.choose w I j) := by
  have hc : MathFleetVegaCap.choose w I j = MathFleetVegaStructure.choose w I j := by
    funext z
    by_cases hz : z ∈ I
    · simp [MathFleetVegaCap.choose, MathFleetVegaCap.fill, MathFleetVegaStructure.choose,
        MathFleetVegaStructure.mass, hz]
    · by_cases hj : z = j <;>
        simp [MathFleetVegaCap.choose, MathFleetVegaCap.fill, MathFleetVegaStructure.choose,
          MathFleetVegaStructure.mass, hz, hj]
  rw [hc, MathFleetVegaCap.Q_expansion, MathFleetVegaStructure.Q_expansion]

theorem H1_of_residual (hr : Residual) : H1 := by
  unfold H1
  dsimp only
  intro w hw hs h01 h34 h16 h47 hb hdens hind hobs hcore
  have from_mask :
      (∃ (I : Finset MathFleetVegaStructure.V) (j : MathFleetVegaStructure.V), j ∉ I ∧
        MathFleetVegaStructure.mass w I ≤ 1 / 2 ∧ 1 / 2 - MathFleetVegaStructure.mass w I ≤ w j ∧
        25 * MathFleetVegaStructure.Q (MathFleetVegaStructure.choose w I j) ≤ 1) →
      ∃ (I : Finset MathFleetVegaStructure.V) (j : MathFleetVegaStructure.V), j ∉ I ∧
        (∑ v ∈ I, w v) ≤ 1 / 2 ∧ 1 / 2 - (∑ v ∈ I, w v) ≤ w j ∧
        25 * MathFleetVegaCap.Q (MathFleetVegaCap.choose w I j) ≤ 1 := by
    rintro ⟨I,j,hj,hm,hc,hq⟩
    exact ⟨I,j,hj,hm,hc, by rwa [shift_mask_energy]⟩
  by_cases hdeg : ∀ v : MathFleetVegaStructure.V, MathFleetVegaStructure.degree w v ≤ 13601 / 40000
  · exact from_mask (MathFleetVegaStructure.degree340025_sparse_mask w hw hs hdeg)
  have htf : ∀ x y z, graph.Adj x y → graph.Adj y z → ¬ graph.Adj x z :=
    MathFleetVegaStructure.adj_triangle_free
  have hi : ∀ I : Finset MathFleetVegaStructure.V, (∀ x ∈ I, ∀ y ∈ I, ¬ graph.Adj x y) →
      (∑ v ∈ I, w v) ≤ 2 / 5 := fun I hI => le_of_lt (hind I hI)
  by_cases heavy : ∃ v : MathFleetVegaStructure.V, 17 / 80 ≤ w v
  · obtain ⟨v, hv⟩ := heavy
    exact from_mask (MathFleetHeavyVertex.heavy_vertex_mask graph htf w hw hs hi v hv)
  have light : ∀ v : MathFleetVegaStructure.V, w v < 17 / 80 := by
    intro v
    exact lt_of_not_ge (fun h => heavy ⟨v,h⟩)
  by_cases cyl : ∃ c : Fin 5 → MathFleetVegaStructure.V,
      (∀ i j, graph.Adj (c i) (c j) ↔ MathFleetC5Incidence.cycAdj i j) ∧
      13 * (∑ v ∈ MathFleetC5Incidence.bad graph.Adj c, w v) +
        6 * (∑ v ∈ MathFleetC5Incidence.extraTwins graph.Adj c, w v) ≤ 2 / 5
  · obtain ⟨c,hc,hm⟩ := cyl
    exact from_mask (MathFleetC5Incidence.near_cycle_sparse_mask graph c htf hc w hw hs hi hm)
  · exact hr w hw hs h01 h34 h16 h47 hb hdens hind hobs hcore hdeg light
      (fun c hc => lt_of_not_ge (fun hm => cyl ⟨c,hc,hm⟩))

end MathFleetCanonicalVega
