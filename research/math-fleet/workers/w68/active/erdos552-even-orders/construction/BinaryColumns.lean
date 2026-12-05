import BinaryOrder
import Mathlib.Combinatorics.SimpleGraph.Circulant

namespace W68BinaryColumns

open SimpleGraph W68BinarySwitch

/-- Choose one representative from each of `s` disjoint two-element orbits. -/
theorem representatives {V : Type*} [DecidableEq V] (σ : V → V)
    (hi : Function.Involutive σ) (U : Finset V) (free : ∀ x ∈ U, σ x ≠ x)
    (s : ℕ) (room : 2 * s ≤ U.card) :
    ∃ R : Finset V, R.card = s ∧ R ⊆ U ∧ Disjoint R (R.image σ) := by
  classical
  induction s with
  | zero => exact ⟨∅, rfl, Finset.empty_subset _, by simp⟩
  | succ s ih =>
    obtain ⟨R, hcard, hsub, hd⟩ := ih (by omega)
    have hused : (R ∪ R.image σ).card = 2 * s := by
      rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective R hi.injective, hcard]
      omega
    obtain ⟨x, hx, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (R ∪ R.image σ).card < U.card by omega)
    have hxR : x ∉ R := fun h => hu (Finset.mem_union_left _ h)
    have hxI : x ∉ R.image σ := fun h => hu (Finset.mem_union_right _ h)
    have hσR : σ x ∉ R := fun h => hxI (Finset.mem_image.mpr ⟨σ x, h, hi x⟩)
    refine ⟨insert x R, by simp [hxR, hcard], Finset.insert_subset_iff.mpr ⟨hx, hsub⟩, ?_⟩
    rw [Finset.image_insert, Finset.disjoint_left]
    intro z hz hσz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · rcases Finset.mem_insert.mp hσz with he | he
      · exact free x hx he.symm
      · exact hxI he
    · rcases Finset.mem_insert.mp hσz with he | he
      · exact hσR (he ▸ hz)
      · exact Finset.disjoint_left.mp hd hz he

section Field

variable {F : Type*} [Field F] [CharP F 2] [Fintype F]

private theorem partner_zero : partner (0 : F) = 0 := by
  simp [partner, CharTwo.add_self_eq_zero]

private theorem partner_one : partner (1 : F) = 1 := by
  simp [partner, CharTwo.add_self_eq_zero]

/-- Pair the first and second copies of `Fin s` by the field involution. -/
theorem paired_labels (s : ℕ) (room : 2 * s + 2 ≤ Fintype.card F) :
    ∃ f : (Fin s ⊕ Fin s) ↪ F, (∀ i, f i ≠ 0 ∧ f i ≠ 1) ∧
      ∀ i, f (.inr i) = partner (f (.inl i)) := by
  classical
  let U : Finset F := (Finset.univ.erase (0 : F)).erase 1
  have memU (x : F) : x ∈ U ↔ x ≠ 0 ∧ x ≠ 1 := by simp [U, and_comm]
  have hU : U.card = Fintype.card F - 2 := by
    change ((Finset.univ.erase (0 : F)).erase 1).card = _
    rw [Finset.card_erase_of_mem (by simp), Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]
    omega
  obtain ⟨R, hcard, hsub, hd⟩ := representatives partner partner_involutive U
    (fun x hx he => (memU x |>.mp hx).1 (partner_fixed (memU x |>.mp hx).2 he)) s (by omega)
  let e : Fin s ≃ R := (Finset.equivFinOfCardEq hcard).symm
  let f : Fin s ⊕ Fin s → F := Sum.elim (fun i => (e i).1) (fun i => partner (e i).1)
  have inv : Function.Injective (partner : F → F) := partner_involutive.injective
  have aside (i j : Fin s) : (e i).1 ≠ partner (e j).1 := by
    intro he
    exact Finset.disjoint_left.mp hd (e i).2
      (Finset.mem_image.mpr ⟨(e j).1, (e j).2, he.symm⟩)
  have hinj : Function.Injective f := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (e.injective (Subtype.ext h))
    · exact (aside i j h).elim
    · exact (aside j i h.symm).elim
    · exact congrArg Sum.inr (e.injective (Subtype.ext (inv h)))
  refine ⟨⟨f, hinj⟩, ?_, fun _ => rfl⟩
  rintro (i | i)
  · exact (memU _).mp (hsub (e i).2)
  · obtain ⟨h0, h1⟩ := (memU _).mp (hsub (e i).2)
    exact ⟨fun he => h0 (inv (he.trans partner_zero.symm)),
      fun he => h1 (inv (he.trans partner_one.symm))⟩

/-- Extend prescribed columns with distinct unused field elements while keeping `1` spare. -/
private theorem pad_labels {T : Type*} [Fintype T] (f : T ↪ F) (fresh : ∀ i, f i ≠ 1)
    (e : ℕ) (room : Fintype.card T + e < Fintype.card F) :
    ∃ col : (T ⊕ Fin e) ↪ F, (∀ x, col x ≠ 1) ∧ ∀ i, col (.inl i) = f i := by
  classical
  let available : Finset F := Finset.univ.erase 1
  let used : Finset F := Finset.univ.image f
  let spare := available \ used
  have incl : used ⊆ available := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_erase.mpr ⟨fresh i, Finset.mem_univ _⟩
  have size : e ≤ Fintype.card spare := by
    rw [Fintype.card_coe, show spare.card = available.card - used.card from
      Finset.card_sdiff_of_subset incl]
    have ha : available.card = Fintype.card F - 1 := by
      exact (Finset.card_erase_of_mem (Finset.mem_univ (1 : F))).trans (by rw [Finset.card_univ])
    have hu : used.card = Fintype.card T := by
      exact (Finset.card_image_of_injective Finset.univ f.injective).trans Finset.card_univ
    omega
  let ex : Fin e ↪ spare := W68BinaryOrder.labels size
  have old_ne_new (i : T) (j : Fin e) : f i ≠ (ex j).1 := by
    intro he
    exact (Finset.mem_sdiff.mp (ex j).2).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, he⟩)
  let col : T ⊕ Fin e → F := Sum.elim f (fun j => (ex j).1)
  have inj : Function.Injective col := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (f.injective h)
    · exact (old_ne_new i j h).elim
    · exact (old_ne_new j i h.symm).elim
    · exact congrArg Sum.inr (ex.injective (Subtype.ext h))
  refine ⟨⟨col, inj⟩, ?_, fun _ => rfl⟩
  rintro (i | j)
  · exact fresh i
  · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp (ex j).2).1).1

end Field

/-- The `s` positive cyclic jumps and their negatives are all distinct when `2*s < t`. -/
theorem circulant_columns (s t : ℕ) (hs : 0 < s) (room : 2 * s < t) :
    ∃ H : SimpleGraph (Fin t), (∀ [DecidableRel H.Adj] x, H.degree x = 2 * s) ∧
      ∀ a b : Fin t, b.val = a.val + s → H.Adj a b := by
  classical
  letI : NeZero t := ⟨by omega⟩
  let step : Fin s ↪ Fin t := ⟨fun i => ⟨i.val + 1, by have := i.isLt; omega⟩,
    fun i j h => Fin.ext (by have q := congrArg Fin.val h; change i.val + 1 = j.val + 1 at q; omega)⟩
  have step_ne_zero (i : Fin s) : step i ≠ 0 := by
    intro h
    have q := congrArg Fin.val h
    change i.val + 1 = 0 at q
    omega
  have opposite (i j : Fin s) : step i ≠ -step j := by
    intro he
    have hz : step i + step j = 0 := by rw [he, neg_add_cancel]
    have q := congrArg Fin.val hz
    change (i.val + 1 + (j.val + 1)) % t = 0 at q
    rw [Nat.mod_eq_of_lt (by have := i.isLt; have := j.isLt; omega)] at q
    omega
  let offset : Fin s ⊕ Fin s → Fin t := Sum.elim step (fun i => -step i)
  have offset_inj : Function.Injective offset := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (step.injective h)
    · exact (opposite i j h).elim
    · exact (opposite j i h.symm).elim
    · exact congrArg Sum.inr (step.injective (neg_injective h))
  let H := circulantGraph (Set.range step)
  have forward (x : Fin t) (i : Fin s) : H.Adj x (x + step i) := by
    change x ≠ x + step i ∧
      ((∃ j, step j = x - (x + step i)) ∨ ∃ j, step j = (x + step i) - x)
    refine ⟨?_, Or.inr ⟨i, by abel⟩⟩
    intro h
    exact step_ne_zero i (add_left_cancel (show x + step i = x + 0 by simpa only [add_zero] using h.symm))
  refine ⟨H, ?_, ?_⟩
  · intro _ x
    let neighbors : (Fin s ⊕ Fin s) ↪ Fin t :=
      ⟨fun i => x + offset i, fun _ _ he => offset_inj (add_left_cancel he)⟩
    have key : H.neighborFinset x = Finset.univ.map neighbors := by
      ext y
      rw [H.mem_neighborFinset, Finset.mem_map]
      constructor
      · rintro ⟨_, ⟨i, hi⟩ | ⟨i, hi⟩⟩
        · refine ⟨Sum.inr i, Finset.mem_univ _, ?_⟩
          change x + -step i = y
          rw [hi]; abel
        · refine ⟨Sum.inl i, Finset.mem_univ _, ?_⟩
          change x + step i = y
          rw [hi]; abel
      · rintro ⟨i | i, _, rfl⟩
        · exact forward x i
        · change H.Adj x (x + -step i)
          have h := (forward (x + -step i) i).symm
          simpa only [add_assoc, neg_add_cancel, add_zero] using h
    rw [← H.card_neighborFinset_eq_degree x, key, Finset.card_map, Finset.card_univ,
      Fintype.card_sum, Fintype.card_fin, two_mul]
  · intro a b hb
    let i : Fin s := ⟨s - 1, by omega⟩
    have he : a + step i = b := by
      apply Fin.ext
      change (a.val + (s - 1 + 1)) % t = b.val
      rw [Nat.mod_eq_of_lt (by have := b.isLt; omega)]
      omega
    exact he ▸ forward a i

private abbrev Key (s e : ℕ) := (Fin s ⊕ Fin s) ⊕ Fin e

private def index (s e : ℕ) : Key s e ≃ Fin (s + s + e) :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin e))).trans finSumFinEquiv

private theorem key_card (s e : ℕ) : Fintype.card (Key s e) = s + s + e := by
  simp only [Key, Fintype.card_sum, Fintype.card_fin]

private def active (s e : ℕ) : Finset (Key s e) :=
  (Finset.univ : Finset (Fin s ⊕ Fin s)).map ⟨Sum.inl, Sum.inl_injective⟩

private theorem active_card (s e : ℕ) : (active s e).card = 2 * s := by
  simp only [active, Finset.card_map, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, two_mul]

private def mate {s e : ℕ} : Key s e → Key s e
  | .inl (.inl i) => .inl (.inr i)
  | .inl (.inr i) => .inl (.inl i)
  | .inr j => .inr j

/-- On the paired columns use the complete graph if there are no spare
columns, and the regular circulant on all columns otherwise. -/
private theorem indexed_graph (s e : ℕ) (hs : 0 < s) :
    ∃ H : SimpleGraph (Key s e),
      (∀ [DecidableRel H.Adj] x, H.degree x + (if e = 0 then 1 else 0) = 2 * s) ∧
      ∀ i : Fin s, H.Adj (.inl (.inl i)) (.inl (.inr i)) := by
  classical
  by_cases he : e = 0
  · subst e
    refine ⟨⊤, ?_, ?_⟩
    · intro _ x
      have deg : (⊤ : SimpleGraph (Key s 0)).degree x = Fintype.card (Key s 0) - 1 :=
        SimpleGraph.IsRegularOfDegree.top.degree_eq x
      rw [deg, key_card, if_pos rfl]
      omega
    · intro i
      change (Sum.inl (Sum.inl i) : Key s 0) ≠ .inl (.inr i)
      simp
  · obtain ⟨G, hreg, hpair⟩ := circulant_columns s (s + s + e) hs (by omega)
    let v := index s e
    refine ⟨G.comap v, ?_, ?_⟩
    · intro _ x
      have h := (SimpleGraph.Iso.comap v G).degree_eq x
      change G.degree (v x) = (G.comap v).degree x at h
      rw [if_neg he, Nat.add_zero, ← h]
      exact hreg _
    · intro i
      apply hpair
      change s + i.val = i.val + s
      omega

private theorem tile_blocks {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (s e r : ℕ) (hs : 0 < s) (hroom : 2 * s + 2 ≤ Fintype.card F)
    (hdims : s + s + e < Fintype.card F) (hr : r ≤ Fintype.card F) :
    W68BinaryInsertions.Realized ((s + s + e) * Fintype.card F + r) (2 * s) := by
  classical
  obtain ⟨f, hf, hpairs⟩ := paired_labels (F := F) s hroom
  obtain ⟨col, fresh, hcol⟩ := pad_labels f (fun i => (hf i).2) e (by
    simpa only [Fintype.card_sum, Fintype.card_fin] using hdims)
  obtain ⟨H, hdeg, hedge⟩ := indexed_graph s e hs
  let inner := decide (e = 0)
  have nz : inner = true → ∀ x, col x ≠ 0 := by
    intro hi x
    have he : e = 0 := of_decide_eq_true hi
    rcases x with i | j
    · rw [hcol]
      exact (hf i).1
    · have hj := j.isLt
      omega
  have closed : ∀ x ∈ active s e, mate x ∈ active s e := by
    intro x hx
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx
    rcases u with i | i
    · exact Finset.mem_map.mpr ⟨.inr i, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_map.mpr ⟨.inl i, Finset.mem_univ _, rfl⟩
  have hp : ∀ x ∈ active s e, col (mate x) = partner (col x) := by
    intro x hx
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx
    rcases u with i | i
    · change col (.inl (.inr i)) = partner (col (.inl (.inl i)))
      simpa only [hcol] using hpairs i
    · change col (.inl (.inl i)) = partner (col (.inl (.inr i)))
      rw [hcol, hcol, hpairs, partner_involutive]
  have paired : ∀ x ∈ active s e, H.Adj x (mate x) := by
    intro x hx
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx
    rcases u with i | i
    · exact hedge i
    · exact (hedge i).symm
  have degree : ∀ x, H.degree x + (if inner then 1 else 0) = (active s e).card := by
    intro x
    rw [active_card]
    by_cases he : e = 0 <;> simpa [inner, he] using hdeg x
  have actual := W68BinaryLift.lift_and_insert H col fresh inner nz (active s e) mate
    closed hp paired degree (W68BinaryOrder.labels (F := F) hr)
  simpa only [key_card, active_card] using actual

/-- The affine column construction realizes every admissible rectangle and partial column. -/
theorem realized_tile (F : Type*) [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (k t r : ℕ) (hk : 2 ≤ k) (heven : k % 2 = 0) (hroom : k + 2 ≤ Fintype.card F)
    (hkt : k ≤ t) (ht : t < Fintype.card F) (hr : r ≤ Fintype.card F) :
    W68BinaryInsertions.Realized (t * Fintype.card F + r) k := by
  have ke : 2 * (k / 2) = k := by omega
  have te : k / 2 + k / 2 + (t - k) = t := by omega
  have cert := tile_blocks (F := F) (k / 2) (t - k) r (by omega)
    (by simpa only [ke] using hroom) (by simpa only [te] using ht) hr
  simpa only [te, ke] using cert

#print axioms W68BinaryColumns.realized_tile

end W68BinaryColumns
