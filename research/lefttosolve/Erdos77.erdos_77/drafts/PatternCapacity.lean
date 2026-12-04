import Support

/-!
Uncompiled development candidate. Two deterministic constant-pattern
blocks and their exact clique-cap bounds. Not the parent limit theorem.
-/
namespace Erdos77PatternCapacity

open scoped BigOperators

def CapOn {U : Type*} (G : SimpleGraph U) (P : U → Prop) (a : ℕ) : Prop :=
  ∀ S : Finset U, G.IsClique (S : Set U) →
    (∀ v ∈ S, P v) → S.card ≤ a

theorem capOn_mono {U : Type*} {G : SimpleGraph U} {P : U → Prop}
    {a b : ℕ} (h : CapOn G P a) (hab : a ≤ b) : CapOn G P b :=
  fun S hS hP => (h S hS hP).trans hab

theorem capOn_of_cliqueFree {U : Type*} {G : SimpleGraph U} {a : ℕ}
    (h : G.CliqueFree (a + 1)) (P : U → Prop) : CapOn G P a := by
  intro S hS _
  by_contra! hb
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (show a + 1 ≤ S.card by omega)
  exact h T ⟨hS.subset (Finset.coe_subset.mpr hTS), hT⟩

theorem cliqueFree_of_capOn {U : Type*} {G : SimpleGraph U} {a : ℕ}
    (h : CapOn G (fun _ => True) a) : G.CliqueFree (a + 1) := by
  intro S hS
  have hh := h S hS.isClique (fun _ _ => trivial)
  have hc := hS.card_eq
  omega

def appendBlock {U V : Type*} (G : SimpleGraph U) (H : SimpleGraph V)
    (P : U → Prop) : SimpleGraph (U ⊕ V) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inr u, Sum.inr v => H.Adj u v
    | Sum.inl u, Sum.inr _ => P u
    | Sum.inr _, Sum.inl u => P u
  symm := ⟨by
    intro x y h
    cases x <;> cases y
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    intro x
    cases x with
    | inl u => exact G.loopless.irrefl u
    | inr v => exact H.loopless.irrefl v⟩

theorem compl_appendBlock {U V : Type*} (G : SimpleGraph U)
    (H : SimpleGraph V) (P : U → Prop) :
    (appendBlock G H P)ᶜ = appendBlock Gᶜ Hᶜ (fun u => ¬ P u) := by
  ext x y
  cases x <;> cases y <;> simp [appendBlock, SimpleGraph.compl_adj]

/-- Clique cap after appending a block, restricted to any vertex predicate.
The old intersection cap is needed only when the clique meets the new block. -/
theorem capOn_appendBlock {U V : Type*} [Fintype U] [Fintype V]
    (G : SimpleGraph U) (H : SimpleGraph V) (P : U → Prop)
    (W : U ⊕ V → Prop) (a b c : ℕ)
    (hG : CapOn G (fun u => W (Sum.inl u)) a)
    (hGP : CapOn G (fun u => W (Sum.inl u) ∧ P u) b)
    (hH : CapOn H (fun v => W (Sum.inr v)) c) :
    CapOn (appendBlock G H P) W (max a (b + c)) := by
  classical
  intro S hS hW
  let L : Finset U := Finset.univ.filter (fun u => Sum.inl u ∈ S)
  let T : Finset V := Finset.univ.filter (fun v => Sum.inr v ∈ S)
  let il : U ↪ U ⊕ V := ⟨Sum.inl, fun _ _ h => Sum.inl.inj h⟩
  let ir : V ↪ U ⊕ V := ⟨Sum.inr, fun _ _ h => Sum.inr.inj h⟩
  have hL (u : U) : u ∈ L ↔ Sum.inl u ∈ S := by simp [L]
  have hT (v : V) : v ∈ T ↔ Sum.inr v ∈ S := by simp [T]
  have hsplit : L.map il ∪ T.map ir = S := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
        exact (hL u).mp hu
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
        exact (hT v).mp hv
    · intro hx
      cases x with
      | inl u =>
        exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨u, (hL u).mpr hx, rfl⟩)
      | inr v =>
        exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨v, (hT v).mpr hx, rfl⟩)
  have hd : Disjoint (L.map il) (T.map ir) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v, _, hv⟩ := Finset.mem_map.mp hy
    change Sum.inr v = Sum.inl u at hv
    cases hv
  have hc : L.card + T.card = S.card := by
    calc
      L.card + T.card = (L.map il ∪ T.map ir).card := by
        rw [Finset.card_union_of_disjoint hd, Finset.card_map, Finset.card_map]
      _ = S.card := by rw [hsplit]
  have hlc : G.IsClique (L : Set U) := by
    intro u hu v hv huv
    exact hS ((hL u).mp hu) ((hL v).mp hv) (fun h => huv (Sum.inl.inj h))
  have htc : H.IsClique (T : Set V) := by
    intro u hu v hv huv
    exact hS ((hT u).mp hu) ((hT v).mp hv) (fun h => huv (Sum.inr.inj h))
  have hLW : ∀ u ∈ L, W (Sum.inl u) := fun u hu => hW _ ((hL u).mp hu)
  have hTW : ∀ v ∈ T, W (Sum.inr v) := fun v hv => hW _ ((hT v).mp hv)
  by_cases hz : T.card = 0
  · have ha := hG L hlc hLW
    have hh : a ≤ max a (b+c) := le_max_left _ _
    omega
  · obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hz)
    have hp : ∀ u ∈ L, W (Sum.inl u) ∧ P u := by
      intro u hu
      exact ⟨hLW u hu, hS ((hL u).mp hu) ((hT v).mp hv) (by simp)⟩
    have hb := hGP L hlc hp
    have hcc := hH T htc hTW
    have hh : b+c ≤ max a (b+c) := le_max_right _ _
    omega

def twoPattern {U V W : Type*} (G : SimpleGraph U) (H : SimpleGraph V)
    (K : SimpleGraph W) (P Q : U → Prop) (e : Prop) :
    SimpleGraph ((U ⊕ V) ⊕ W) :=
  appendBlock (appendBlock G H P) K (Sum.elim Q (fun _ => e))

theorem compl_twoPattern {U V W : Type*} (G : SimpleGraph U)
    (H : SimpleGraph V) (K : SimpleGraph W) (P Q : U → Prop) (e : Prop) :
    (twoPattern G H K P Q e)ᶜ =
      twoPattern Gᶜ Hᶜ Kᶜ (fun u => ¬ P u) (fun u => ¬ Q u) (¬ e) := by
  unfold twoPattern
  rw [compl_appendBlock, compl_appendBlock]
  have he : (fun t : U ⊕ V => ¬ Sum.elim Q (fun _ => e) t) =
      Sum.elim (fun u => ¬ Q u) (fun _ => ¬ e) := by
    funext t
    cases t <;> rfl
  rw [he]

/-- One-color half of the two-block packing condition. Apply to the
complement with the opposite inter-block color for the other half. -/
theorem twoPattern_cap {U V W : Type*} [Fintype U] [Fintype V] [Fintype W]
    (G : SimpleGraph U) (H : SimpleGraph V) (K : SimpleGraph W)
    (P Q : U → Prop) (e : Prop) (k a b d x z : ℕ)
    (hg : CapOn G (fun _ => True) k)
    (hp : CapOn G P a) (hq : CapOn G Q b)
    (hd : CapOn G (fun u => Q u ∧ P u) d)
    (hx : CapOn H (fun _ => True) x)
    (hz : CapOn K (fun _ => True) z)
    (ha : a+x ≤ k) (hb : b+z ≤ k) (hj : e → d+x+z ≤ k) :
    CapOn (twoPattern G H K P Q e) (fun _ => True) k := by
  have hi0 : CapOn (appendBlock G H P) (fun _ => True) (max k (a+x)) := by
    apply capOn_appendBlock G H P (fun _ => True) k a x hg _ hx
    intro S hS hs
    exact hp S hS (fun u hu => (hs u hu).2)
  have hi := capOn_mono hi0 (max_le (le_refl k) ha)
  have hrest : CapOn (appendBlock G H P) (Sum.elim Q (fun _ => e)) (k-z) := by
    by_cases he : e
    · have h0 : CapOn (appendBlock G H P) (Sum.elim Q (fun _ => e)) (max b (d+x)) := by
        apply capOn_appendBlock G H P (Sum.elim Q (fun _ => e)) b d x hq hd
        intro S hS _
        exact hx S hS (fun _ _ => trivial)
      have hh := hj he
      exact capOn_mono h0 (max_le (by omega) (by omega))
    · have h0 : CapOn (appendBlock G H P) (Sum.elim Q (fun _ => e)) (max b (b+0)) := by
        apply capOn_appendBlock G H P (Sum.elim Q (fun _ => e)) b b 0 hq
        · intro S hS hs
          exact hq S hS (fun u hu => (hs u hu).1)
        · intro S _ hs
          by_contra! hn
          obtain ⟨v, hv⟩ := Finset.card_pos.mp hn
          exact he (hs v hv)
      exact capOn_mono h0 (max_le (by omega) (by omega))
  have hout : CapOn (twoPattern G H K P Q e) (fun _ => True)
      (max k (k-z+z)) := by
    unfold twoPattern
    apply capOn_appendBlock (appendBlock G H P) K
      (Sum.elim Q (fun _ => e)) (fun _ => True) k (k-z) z hi _ hz
    intro S hS hs
    exact hrest S hS (fun t ht => (hs t ht).2)
  exact capOn_mono hout (max_le (le_refl k) (by omega))

/-- Exact diagonal Ramsey threshold applied to the concrete spliced graph. -/
theorem order_lt_diagonal_of_caps {U V W : Type*}
    [Fintype U] [Fintype V] [Fintype W]
    (G : SimpleGraph ((U ⊕ V) ⊕ W)) (k : ℕ)
    (hr : CapOn G (fun _ => True) k)
    (hb : CapOn Gᶜ (fun _ => True) k) :
    Fintype.card U + Fintype.card V + Fintype.card W <
      SimpleGraph.diagonalRamsey (k+1) := by
  by_contra! hn
  have hh : SimpleGraph.diagonalRamsey (k+1) ≤ Fintype.card ((U ⊕ V) ⊕ W) := by
    simpa using hn
  exact Erdos77Bounds.diagonalRamsey_property_of_card (k+1) hh G
    ⟨cliqueFree_of_capOn hr, cliqueFree_of_capOn hb⟩

/-- Realize an exact inner Ramsey block under its threshold positivity.
The ordinary positivity fact is separate from the cap conversion. -/
theorem exists_ramseyBlock (a b : ℕ)
    (hpos : 0 < SimpleGraph.classicalRamsey (a+1) (b+1)) :
    ∃ G : SimpleGraph (Fin (SimpleGraph.classicalRamsey (a+1) (b+1)-1)),
      CapOn G (fun _ => True) a ∧ CapOn Gᶜ (fun _ => True) b := by
  obtain ⟨G, hr, hb⟩ := Erdos77Bounds.exists_ramseyFree_of_lt
    (n := SimpleGraph.classicalRamsey (a+1) (b+1)-1)
    (k := a+1) (l := b+1) (by omega)
  exact ⟨G, capOn_of_cliqueFree hr _, capOn_of_cliqueFree hb _⟩

theorem slack_of_packing (h B C : ℕ) (hp : B+C ≤ h) : C ≤ h-B := by omega

/-- Numeric part of (17), given monotonicity and the two-block gate (15). -/
theorem intersection_loss_lt {F : ℕ → ℕ → ℕ}
    (mono : ∀ {a b c d : ℕ}, a ≤ c → b ≤ d → F a b ≤ F c d)
    (z delta w r s slack : ℕ)
    (hr : r ≤ z) (hs : s ≤ w) (hlarge : slack < F r s)
    (hpack : F (min z delta) w ≤ slack) : delta < r := by
  by_contra! hn
  have hle := mono (le_min hr hn) hs
  omega

/-- A necessary deletion budget for a partition with restricted red and
blue clique caps. This is the size obstruction complementary to packing. -/
theorem partition_budget_lower {U : Type*} [Fintype U]
    (G : SimpleGraph U) (A D : Finset U) (k s t n h : ℕ)
    (hn : n = A.card + D.card + h)
    (hG : G.CliqueFree k) (hGc : Gᶜ.CliqueFree k)
    (hA : ∀ S ⊆ A, ¬ G.IsNClique s S)
    (hD : ∀ S ⊆ D, ¬ Gᶜ.IsNClique t S) :
    n ≤ h + (SimpleGraph.classicalRamsey s k - 1) +
      (SimpleGraph.classicalRamsey t k - 1) := by
  have ha := Erdos77Finite.card_le_ramsey_pred G A s k hA hGc
  have hd := Erdos77Finite.card_le_ramsey_pred Gᶜ D t k hD
    (by simpa using hG)
  omega

/-- Large residual capacities force a finite Ramsey bound on the number
of template vertices. No common-neighborhood selection assumption. -/
theorem weighted_template_count {I : Type*} (T : SimpleGraph I)
    (A : Finset I) (x y : I → ℕ) (a b r s K : ℕ)
    (ha : ∀ i ∈ A, a ≤ x i) (hb : ∀ i ∈ A, b ≤ y i)
    (hr : K < r*a) (hs : K < s*b)
    (hred : ∀ S : Finset I, T.IsNClique r S → (∑ i ∈ S, x i) ≤ K)
    (hblue : ∀ S : Finset I, Tᶜ.IsNClique s S → (∑ i ∈ S, y i) ≤ K) :
    A.card ≤ SimpleGraph.classicalRamsey r s - 1 := by
  classical
  by_contra hn
  have hc : SimpleGraph.classicalRamsey r s ≤ A.card := by omega
  rcases Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card T r s A hc with
    ⟨S, hSA, hS⟩ | ⟨S, hSA, hS⟩
  · have hsum : r*a ≤ ∑ i ∈ S, x i := by
      calc
        r*a = ∑ i ∈ S, a := by simp [hS.card_eq, Nat.mul_comm]
        _ ≤ ∑ i ∈ S, x i := Finset.sum_le_sum (fun i hi => ha i (hSA hi))
    exact (Nat.not_lt_of_ge (hsum.trans (hred S hS))) hr
  · have hsum : s*b ≤ ∑ i ∈ S, y i := by
      calc
        s*b = ∑ i ∈ S, b := by simp [hS.card_eq, Nat.mul_comm]
        _ ≤ ∑ i ∈ S, y i := Finset.sum_le_sum (fun i hi => hb i (hSA hi))
    exact (Nat.not_lt_of_ge (hsum.trans (hblue S hS))) hs

#print axioms weighted_template_count

#print axioms partition_budget_lower
#print axioms capOn_mono
#print axioms capOn_of_cliqueFree
#print axioms cliqueFree_of_capOn
#print axioms compl_appendBlock
#print axioms capOn_appendBlock
#print axioms compl_twoPattern
#print axioms twoPattern_cap
#print axioms order_lt_diagonal_of_caps
#print axioms exists_ramseyBlock
#print axioms slack_of_packing
#print axioms intersection_loss_lt

end Erdos77PatternCapacity
