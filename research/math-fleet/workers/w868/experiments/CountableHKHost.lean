import Mathlib
import W868Draft.TracePrecolouring

/-! The node, initial-copy and simultaneous terminal-copy proofs below are adapted from
`lefttosolve2/open-math-agents`, commit 7a3b17b175588feb304daf884b10ed56e35dc851,
`proofs/Erdos595.erdos_595.R3.H1.R2.H1.lean` (blob 4864a06fabd15d24e78a80ab3e60bc2c5ccfc9fa).
The source follows Hajnal and Komjáth, *Embedding graphs into colored graphs*, §1.
We expose the countable backward witnesses and an actual triangle-safe slot palette
of the same accepted host, retaining the full countable vertex-Ramsey arrow. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

namespace W868.CountableHK
open SimpleGraph Cardinal Ordinal

private theorem cliqueFreeOfPairwise {A : Type} {G : SimpleGraph A} {n : ℕ}
    (h : ∀ f : Fin n → A, ¬ ∀ i j, i ≠ j → G.Adj (f i) (f j)) : G.CliqueFree n := by
  by_contra bad
  obtain ⟨f⟩ := (SimpleGraph.not_cliqueFree_iff_top_isContained n).mp bad
  exact h f (fun _ _ hij => f.toHom.map_rel hij)

private theorem pairwiseImpossible {A : Type} {G : SimpleGraph A} {n : ℕ}
    (h : G.CliqueFree n) (f : Fin n → A) (hf : ∀ i j, i ≠ j → G.Adj (f i) (f j)) :
    False := by
  apply (SimpleGraph.not_cliqueFree_iff_top_isContained n).mpr ?_ h
  exact ⟨⟨⟨f, fun hij => hf _ _ hij⟩,
    fun _ _ he => not_not.mp fun hn => (hf _ _ hn).ne he⟩⟩

private theorem fourEdgesImpossible {A : Type} {G : SimpleGraph A} (hG : G.CliqueFree 4)
    {a b d e : A} (hab : G.Adj a b) (had : G.Adj a d) (hae : G.Adj a e)
    (hbd : G.Adj b d) (hbe : G.Adj b e) (hde : G.Adj d e) : False := by
  apply pairwiseImpossible hG ![a, b, d, e]
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | exact hab | exact had | exact hae | exact hbd | exact hbe | exact hde
    | exact hab.symm | exact had.symm | exact hae.symm
    | exact hbd.symm | exact hbe.symm | exact hde.symm


private noncomputable def ordinalAbove {o : Ordinal} {J : Type} (hJ : Cardinal.mk J < o.cof)
    (f : J → o.ToType) : o.ToType :=
  let g (i : J) := Ordinal.ToType.mk.symm (f i)
  Ordinal.ToType.mk
    ⟨⨆ i, (g i).val + 1, Ordinal.iSup_add_one_lt_of_lt_cof hJ (fun i => (g i).property)⟩

private theorem lt_ordinalAbove {o : Ordinal} {J : Type} (hJ : Cardinal.mk J < o.cof)
    (f : J → o.ToType) (i : J) : f i < ordinalAbove hJ f := by
  let g (i : J) := Ordinal.ToType.mk.symm (f i)
  let a : Set.Iio o :=
    ⟨⨆ i, (g i).val + 1, Ordinal.iSup_add_one_lt_of_lt_cof hJ (fun i => (g i).property)⟩
  have h : g i < a := Ordinal.lt_iSup_add_one (fun i => (g i).val) i
  simpa only [a, g, ordinalAbove, OrderIso.apply_symm_apply] using Ordinal.ToType.mk.strictMono h

private abbrev Node (L D : Type) := WType (fun p : L × Set D => p.2)

private def Node.level {L D : Type} (x : Node L D) : L := x.toSigma.1.1

private def Node.slots {L D : Type} (x : Node L D) : Set D := x.toSigma.1.2

private def Node.child {L D : Type} (x : Node L D) (s : x.slots) : Node L D := x.toSigma.2 s

private def Node.lowerEdge {L D : Type} (x y : Node L D) : Prop :=
  ∃ k : y.slots, y.child k = x

private def Node.edge {L D : Type} (x y : Node L D) : Prop := x.lowerEdge y ∨ y.lowerEdge x

/-- Each vertex has a bounded set of earlier neighbors which spans no triangle. -/
private def Node.Valid {L D : Type} [LT L] (x : Node L D) : Prop :=
  (∀ k, (x.child k).level < x.level) ∧
  ∀ a b d : x.slots, (x.child a).edge (x.child b) →
    (x.child a).edge (x.child d) → ¬ (x.child b).edge (x.child d)

private abbrev Vertex (L D : Type) [LT L] := {x : Node L D // x.Valid}

private def Vertex.level {L D : Type} [LT L] (x : Vertex L D) : L := x.val.level

private theorem lowerEdge_lt {L D : Type} [LT L] {x y : Vertex L D}
    (h : x.val.lowerEdge y.val) : x.level < y.level := by
  obtain ⟨k, hk⟩ := h
  have hl := y.property.1 k
  rw [hk] at hl
  exact hl

private def vertexGraph (L D : Type) [Preorder L] : SimpleGraph (Vertex L D) where
  Adj x y := x.val.edge y.val
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun x h => (lt_irrefl x.level) (lowerEdge_lt (h.elim id id))⟩

private theorem adj_lowerEdge {L D : Type} [LinearOrder L] {x y : Vertex L D}
    (hxy : x.level < y.level) (h : (vertexGraph L D).Adj x y) : x.val.lowerEdge y.val :=
  (show x.val.lowerEdge y.val ∨ y.val.lowerEdge x.val from h).resolve_right
    (fun h => hxy.asymm (lowerEdge_lt h))

private theorem vertexGraph_free (L D : Type) [LinearOrder L] : (vertexGraph L D).CliqueFree 4 := by
  classical
  apply cliqueFreeOfPairwise
  intro f hf
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4))
    (Vertex.level ∘ f) Finset.univ_nonempty
  let e := Fin.succAboveEmb m
  have upper (i : Fin 3) : (f (e i)).val.lowerEdge (f m).val := by
    have h := hf (e i) m (Fin.succAbove_ne m i)
    exact (show (f (e i)).val.lowerEdge (f m).val ∨ (f m).val.lowerEdge (f (e i)).val from h)
      |>.resolve_right (fun h => (lowerEdge_lt h).not_ge (hm _ (Finset.mem_univ _)))
  choose k hk using upper
  have adj (i j : Fin 3) (hij : i ≠ j) : ((f m).val.child (k i)).edge ((f m).val.child (k j)) := by
    rw [hk i, hk j]
    exact hf _ _ (e.injective.ne hij)
  exact (f m).property.2 (k 0) (k 1) (k 2) (adj 0 1 (by decide)) (adj 0 2 (by decide))
    (adj 1 2 (by decide))

/-- An ordered presentation with countable sets of earlier neighbours. -/
def SmallBackward {X : Type} (G : SimpleGraph X) : Prop :=
  ∃ (L : Type) (o : LinearOrder L),
    letI : LinearOrder L := o
    ∃ (_ : WellFoundedLT L) (level : X → L),
      (∀ x y, G.Adj x y → level x ≠ level y) ∧
      ∀ z, Countable {x : X // level x < level z ∧ G.Adj x z}

private theorem diffLevel {L D : Type} [LinearOrder L] (x y : Vertex L D)
    (adj : (vertexGraph L D).Adj x y) : x.level ≠ y.level := by
  rcases adj with h | h
  · exact (lowerEdge_lt h).ne
  · exact (lowerEdge_lt h).ne'

private theorem small_backward (L D : Type) [LinearOrder L] [WellFoundedLT L] [Countable D] :
    SmallBackward (vertexGraph L D) := by
  refine ⟨L, inferInstance, inferInstance, Vertex.level, diffLevel, ?_⟩
  intro z
  let E := {x : Vertex L D // x.level < z.level ∧ (vertexGraph L D).Adj x z}
  have hits (x : E) : x.val.val.lowerEdge z.val := adj_lowerEdge x.property.1 x.property.2
  let key (x : E) : D := (hits x).choose.val
  obtain ⟨code, inject⟩ := Countable.exists_injective_nat D
  refine ⟨⟨code ∘ key, inject.comp ?_⟩⟩
  intro x y eq
  have slots : (hits x).choose = (hits y).choose := Subtype.ext eq
  apply Subtype.ext
  apply Subtype.ext
  exact (hits x).choose_spec.symm.trans ((congrArg z.val.child slots).trans (hits y).choose_spec)

private theorem slot_palette (L D : Type) [LinearOrder L] [Countable D] :
    ∃ c : Vertex L D → Vertex L D → ℕ, W868.TracePrecolouring.Good (vertexGraph L D) c := by
  classical
  let : Encodable D := Encodable.ofCountable D
  let paint (x y : Vertex L D) : ℕ :=
    if h : x.val.lowerEdge y.val then Encodable.encode h.choose.val else 0
  let c (x y : Vertex L D) : ℕ :=
    if x.level < y.level then paint x y else if y.level < x.level then paint y x else 0
  have sym (x y : Vertex L D) : c x y = c y x := by
    by_cases h : x.level < y.level
    · simp [c, h, h.asymm]
    · by_cases j : y.level < x.level <;> simp [c, h, j]
  refine ⟨c, sym, ?_⟩
  intro x y z n xy xz yz yxv xzv yzv
  have top (a b t : Vertex L D) (ab : (vertexGraph L D).Adj a b)
      (atop : (vertexGraph L D).Adj a t) (bt : (vertexGraph L D).Adj b t)
      (aLe : a.level ≤ t.level) (bLe : b.level ≤ t.level)
      (an : c a t = n) (bn : c b t = n) : False := by
    have aLt := lt_of_le_of_ne aLe (diffLevel a t atop)
    have bLt := lt_of_le_of_ne bLe (diffLevel b t bt)
    have ha := adj_lowerEdge aLt atop
    have hb := adj_lowerEdge bLt bt
    have encoded : Encodable.encode ha.choose.val = Encodable.encode hb.choose.val := by
      simpa [c, paint, aLt, bLt, ha, hb] using an.trans bn.symm
    have slots : ha.choose = hb.choose := Subtype.ext (Encodable.encode_injective encoded)
    apply ab.ne
    apply Subtype.ext
    exact ha.choose_spec.symm.trans ((congrArg t.val.child slots).trans hb.choose_spec)
  by_cases h : x.level ≤ y.level
  · by_cases j : y.level ≤ z.level
    · exact top x y z xy xz yz (h.trans j) j xzv yzv
    · exact top x z y xz xy yz.symm h (le_of_not_ge j) yxv ((sym z y).trans yzv)
  · by_cases j : x.level ≤ z.level
    · exact top x y z xy xz yz j ((le_of_not_ge h).trans j) xzv yzv
    · exact top y z x yz xy.symm xz.symm (le_of_not_ge h) (le_of_not_ge j)
        ((sym y x).trans yxv) ((sym z x).trans xzv)

private structure InitialCopy {A X L : Type} [LinearOrder A] [LinearOrder L]
    (G : SimpleGraph A) (H : SimpleGraph X) (level : X → L) (χ : X → ℕ) (d : L) (r : ℕ) where
  stop : A
  f : Set.Iio stop → X
  lower : ∀ a, d ≤ level (f a)
  hue : ∀ a, χ (f a) = r
  increasing : StrictMono (level ∘ f)
  adj : ∀ a b, H.Adj (f a) (f b) ↔ G.Adj a.val b.val
  noNext : ∀ y, d ≤ level y → χ y = r →
    (∀ a, level (f a) < level y) →
    (∀ a, H.Adj (f a) y ↔ G.Adj a.val stop) → False

private theorem initialCopy_exists {A X L : Type} [LinearOrder A] [WellFoundedLT A] [LinearOrder L]
    (G : SimpleGraph A) (H : SimpleGraph X) (level : X → L) (χ : X → ℕ) (d : L) (r : ℕ)
    (h : ¬ ∃ (e : A ↪ X) (r : ℕ), (∀ a, χ (e a) = r) ∧
      ∀ a b, H.Adj (e a) (e b) ↔ G.Adj a b) :
    Nonempty (InitialCopy G H level χ d r) := by
  classical
  let wf : WellFounded ((· < ·) : A → A → Prop) := wellFounded_lt
  let fits (a : A) (s : ∀ b, b < a → Option X) (x : X) : Prop :=
    d ≤ level x ∧ χ x = r ∧ ∀ b (hb : b < a), ∃ y,
      s b hb = some y ∧ level y < level x ∧ (H.Adj y x ↔ G.Adj b a)
  let pick (a : A) (s : ∀ b, b < a → Option X) : Option X :=
    if h : ∃ x, fits a s x then some h.choose else none
  let seq : A → Option X := wf.fix pick
  have step (a : A) : seq a = pick a (fun b _ => seq b) := wf.fix_eq pick a
  have spec (a : A) (x : X) (he : seq a = some x) : fits a (fun b _ => seq b) x := by
    rw [step a] at he
    by_cases h : ∃ y, fits a (fun b _ => seq b) y
    · have hxy : h.choose = x := by simpa only [pick, dite_eq_left h, Option.some.injEq] using he
      exact hxy ▸ h.choose_spec
    · simp [pick, h] at he
  have matchPair {a b : A} {x y : X} (ha : seq a = some x) (hb : seq b = some y) (hab : a < b) :
      level x < level y ∧ (H.Adj x y ↔ G.Adj a b) := by
    obtain ⟨z, hz, hlt, hrel⟩ := (spec b y hb).2.2 a hab
    obtain rfl : x = z := Option.some.inj (ha.symm.trans hz)
    exact ⟨hlt, hrel⟩
  have matchAll {a b : A} {x y : X} (ha : seq a = some x) (hb : seq b = some y) :
      H.Adj x y ↔ G.Adj a b := by
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact (matchPair ha hb hab).2
    · obtain rfl : x = y := Option.some.inj (ha.symm.trans hb)
      simp
    · rw [H.adj_comm, G.adj_comm]
      exact (matchPair hb ha hab).2
  have someValue (a : A) (ha : seq a ≠ none) : ∃ x, seq a = some x := by
    cases he : seq a with
    | none => exact (ha he).elim
    | some x => exact ⟨x, rfl⟩
  have missing : ∃ a, seq a = none := by
    by_contra! hnone
    choose f hf using fun a => someValue a (hnone a)
    have hmono : StrictMono (level ∘ f) := fun a b hab => (matchPair (hf a) (hf b) hab).1
    have hinj : Function.Injective f := fun _ _ he => hmono.injective (congrArg level he)
    exact h ⟨⟨f, hinj⟩, r, fun a => (spec a _ (hf a)).2.1, fun a b => matchAll (hf a) (hf b)⟩
  let t := wf.min {a | seq a = none} missing
  have ht : seq t = none := wf.min_mem {a | seq a = none} missing
  have before (a : Set.Iio t) : seq a.val ≠ none :=
    wf.notMem_of_lt_min (s := {a | seq a = none}) (hs := missing) a.property
  choose f hf using fun a => someValue a.val (before a)
  refine ⟨⟨t, f, fun a => (spec a.val _ (hf a)).1, fun a => (spec a.val _ (hf a)).2.1,
    fun a b hab => (matchPair (hf a) (hf b) hab).1,
    fun a b => matchAll (hf a) (hf b), ?_⟩⟩
  intro y hlow hhue hlt hrel
  have hy : ∃ x, fits t (fun b _ => seq b) x :=
    ⟨y, hlow, hhue, fun b hb => ⟨f ⟨b, hb⟩, hf ⟨b, hb⟩, hlt ⟨b, hb⟩, hrel ⟨b, hb⟩⟩⟩
  rw [step t] at ht
  simp [pick, hy] at ht

/-- The finite-clique case of the Hajnal–Komjáth vertex partition construction.
The largest vertex of a clique sees it within just one of the partial copies. -/
theorem smallRamsey {A : Type} [LinearOrder A] [WellFoundedLT A] [Countable A]
    (G : SimpleGraph A) (hG : G.CliqueFree 4) :
    ∃ (X : Type) (H : SimpleGraph X), H.CliqueFree 4 ∧
      (∃ c : X → X → ℕ, W868.TracePrecolouring.Good H c) ∧ SmallBackward H ∧
      ∀ χ : X → ℕ, ∃ (e : A ↪ X) (r : ℕ), (∀ a, χ (e a) = r) ∧
        ∀ a b, H.Adj (e a) (e b) ↔ G.Adj a b := by
  classical
  let D := ℕ × A
  let K := ℕ × A × D
  let κ := ℵ₀ ⊔ (Cardinal.mk K ⊔ (Cardinal.mk D ⊔ Cardinal.mk A))
  let J := (Order.succ κ).ord.ToType
  let o := (Order.succ (Order.succ κ)).ord
  let L := o.ToType
  have hκ : ℵ₀ ≤ κ := le_sup_left
  have hsize : o.cof = Order.succ (Order.succ κ) :=
    (Cardinal.isRegular_succ (hκ.trans (Order.le_succ κ))).cof_ord
  have hκ_lt : κ < o.cof := by rw [hsize]; exact (Order.lt_succ κ).trans (Order.lt_succ _)
  have hcK : Cardinal.mk K ≤ κ := le_sup_left.trans le_sup_right
  have hcD : Cardinal.mk D < o.cof :=
    (le_sup_left.trans (le_sup_right.trans le_sup_right)).trans_lt hκ_lt
  have hcA : Cardinal.mk A ≤ κ := le_sup_right.trans (le_sup_right.trans le_sup_right)
  have hcNat : Cardinal.mk ℕ < o.cof := by rw [Cardinal.mk_nat]; exact hκ.trans_lt hκ_lt
  have hJ : Cardinal.mk J = Order.succ κ := by rw [Cardinal.mk_toType, Cardinal.card_ord]
  have hcJ : Cardinal.mk J < o.cof := by rw [hJ, hsize]; exact Order.lt_succ _
  have smallA (a : A) : Cardinal.mk (Set.Iio a) < o.cof :=
    ((Cardinal.mk_subtype_le _).trans hcA).trans_lt hκ_lt
  let X := Vertex L D
  let H := vertexGraph L D
  refine ⟨X, H, vertexGraph_free L D, slot_palette L D, small_backward L D, ?_⟩
  intro χ
  by_contra absent
  let Partial (d : L) (r : ℕ) := InitialCopy G H Vertex.level χ d r
  have part (d : L) (r : ℕ) : Nonempty (Partial d r) :=
    initialCopy_exists G H Vertex.level χ d r absent
  have hzero : (0 : Ordinal) < o := by
    by_contra! h
    have hz : o = 0 := le_antisymm h bot_le
    simp [hz] at hcNat
  let zero : L := Ordinal.ToType.mk ⟨0, hzero⟩
  let dead (r : ℕ) : Prop := ∃ d : L, ∀ x : X, d ≤ x.level → χ x ≠ r
  let cutoff (r : ℕ) : L := if h : dead r then h.choose else zero
  let start := ordinalAbove hcNat cutoff
  have absentAt (r : ℕ) (h : dead r) (x : X) (hx : start ≤ x.level) : χ x ≠ r := by
    have hc : cutoff r = h.choose := dite_eq_left h
    exact h.choose_spec x ((hc ▸ (lt_ordinalAbove hcNat cutoff r).le).trans hx)
  let Good (b d : L) (r : ℕ) : Prop :=
    ∃ p : Partial d r, ∀ a x, b ≤ (x : X).level → x.level < d → ¬ H.Adj x (p.f a)
  have lowerPart (d e : L) (hstart : start ≤ d) (hde : d ≤ e) (r : ℕ) (p : Partial e r) :
      ∃ q : Partial d r, q.stop = p.stop ∧
        ∀ (a : Set.Iio q.stop) (b : Set.Iio p.stop), a.val = b.val → q.f a = p.f b := by
    let q : Partial d r := {
      stop := p.stop
      f := p.f
      lower := fun a => hde.trans (p.lower a)
      hue := p.hue
      increasing := p.increasing
      adj := p.adj
      noNext := by
        intro y hlo hhue hlt hrel
        by_cases h : e ≤ y.level
        · exact p.noNext y h hhue hlt hrel
        by_cases hp : Nonempty (Set.Iio p.stop)
        · exact h ((p.lower hp.some).trans (hlt hp.some).le)
        · by_cases hr : dead r
          · exact absentAt r hr y (hstart.trans hlo) hhue
          · have hy : ∃ x : X, e ≤ x.level ∧ χ x = r := by
              by_contra! h'
              exact hr ⟨e, h'⟩
            obtain ⟨x, hx, hc⟩ := hy
            exact p.noNext x hx hc (fun a => (hp ⟨a⟩).elim) (fun a => (hp ⟨a⟩).elim) }
    exact ⟨q, rfl, fun _ _ he => congrArg p.f (Subtype.ext he)⟩
  have goodBase : ∃ b : L, start ≤ b ∧ ∀ d : L, b ≤ d → ∀ r, Good b d r := by
    by_contra! h
    let bad (b : L) (hb : start ≤ b) := h b hb
    let step (j : J) (prev : ∀ i, i < j → L × L × ℕ) : L × L × ℕ :=
      let bounds (i : Set.Iio j) := (prev i.val i.property).2.1
      let hsmall := (Cardinal.mk_subtype_le (fun i : J => i < j)).trans_lt hcJ
      let b := max start (ordinalAbove hsmall bounds)
      let w := bad b (le_max_left _ _)
      (b, w.choose, w.choose_spec.2.choose)
    let intervals : J → L × L × ℕ := wellFounded_lt.fix step
    have unfoldStep (j : J) :
        intervals j = step j (fun i _ => intervals i) := wellFounded_lt.fix_eq step j
    have specs (j : J) : start ≤ (intervals j).1 ∧ (intervals j).1 ≤ (intervals j).2.1 ∧
        ¬ Good (intervals j).1 (intervals j).2.1 (intervals j).2.2 := by
      rw [unfoldStep]
      exact ⟨le_max_left _ _, (bad _ (le_max_left _ _)).choose_spec.1,
        (bad _ (le_max_left _ _)).choose_spec.2.choose_spec⟩
    have separated {i j : J} (hij : i < j) : (intervals i).2.1 < (intervals j).1 := by
      conv_rhs => rw [unfoldStep]
      exact (lt_ordinalAbove _ (fun k : Set.Iio j => (intervals k.val).2.1) ⟨i, hij⟩).trans_le
        (le_max_right _ _)
    let top := ordinalAbove hcJ (fun j => (intervals j).2.1)
    have ht (i : J) : (intervals i).2.1 < top :=
      lt_ordinalAbove hcJ (fun j => (intervals j).2.1) i
    let p (r : ℕ) : Partial top r := (part top r).some
    let Codes := Σ r : ℕ, Σ a : Set.Iio (p r).stop, ((p r).f a).val.slots
    let reaches (s : Codes) : L := (((p s.1).f s.2.1).val.child s.2.2).level
    have hit (i : J) :
        ∃ s : Codes, (intervals i).1 ≤ reaches s ∧ reaches s < (intervals i).2.1 := by
      let b := (intervals i).1
      let d := (intervals i).2.1
      let r := (intervals i).2.2
      have hbad : ¬ Good b d r := (specs i).2.2
      obtain ⟨q, hstop, hq⟩ := lowerPart d top ((specs i).1.trans (specs i).2.1) (ht i).le r (p r)
      have collide : ∃ a : Set.Iio q.stop, ∃ x : X, b ≤ x.level ∧ x.level < d ∧ H.Adj x (q.f a) := by
        by_contra! h'
        apply hbad
        refine ⟨q, fun a x hx1 hx2 hxy => ?_⟩
        exact h' a x hx1 hx2 hxy
      obtain ⟨a, x, hx1, hx2, hxa⟩ := collide
      let a' : Set.Iio (p r).stop := ⟨a.val, hstop ▸ a.property⟩
      rw [hq a a' rfl] at hxa
      have below : x.level < ((p r).f a').level := hx2.trans_le ((ht i).le.trans ((p r).lower a'))
      obtain ⟨k, hk⟩ := adj_lowerEdge below hxa
      refine ⟨⟨r, a', k⟩, ?_⟩
      change b ≤ (((p r).f a').val.child k).level ∧ (((p r).f a').val.child k).level < d
      rw [hk]
      exact ⟨hx1, hx2⟩
    choose code hcode using hit
    have codeInj : Function.Injective code := by
      intro i j he
      have hsep {i j : J} (hlt : i < j) (he : code i = code j) : False := by
        exact ((hcode i).2.trans ((separated hlt).trans_le (hcode j).1)).ne
          (congrArg reaches he)
      rcases lt_trichotomy i j with hij | hij | hij
      · exact (hsep hij he).elim
      · exact hij
      · exact (hsep hij he.symm).elim
    let flatten (s : Codes) : K := (s.1, s.2.1.val, s.2.2.val)
    have flatInj : Function.Injective flatten := by
      rintro ⟨r, a, k⟩ ⟨s, b, j⟩ h
      have hrs : r = s := congrArg Prod.fst h
      subst s
      have hab : a = b := Subtype.ext (congrArg (fun t : K => t.2.1) h)
      subst b
      have hkj : k = j := Subtype.ext (congrArg (fun t : K => t.2.2) h)
      subst j
      rfl
    have hc := (Cardinal.mk_le_of_injective (flatInj.comp codeInj)).trans hcK
    rw [hJ] at hc
    exact (Order.lt_succ κ).not_ge hc
  obtain ⟨base, _, hgood⟩ := goodBase
  let pick (r : ℕ) (d : Set.Ici base) : Partial d.val r := (hgood d.val d.property r).choose
  let next (r : ℕ) (d : Set.Ici base) : Set.Ici base :=
    let p := pick r d
    ⟨max d.val (ordinalAbove (smallA p.stop) fun a => (p.f a).level), by
      apply le_trans (show base ≤ d.val from d.property)
      exact le_max_left _ _⟩
  let threshold : ℕ → Set.Ici base := Nat.rec ⟨base, show base ≤ base from le_rfl⟩ next
  let p (r : ℕ) : Partial (threshold r).val r := pick r (threshold r)
  have later (r : ℕ) (a : Set.Iio (p r).stop) : ((p r).f a).level < (threshold (r+1)).val :=
    (lt_ordinalAbove _ (fun a => ((p r).f a).level) a).trans_le (le_max_right _ _)
  have thresholds : Monotone (fun r => (threshold r).val) :=
    monotone_nat_of_le_succ (fun _ => le_max_left _ _)
  have separate {r s : ℕ} (hrs : r ≠ s)
      (a : Set.Iio (p r).stop) (b : Set.Iio (p s).stop) : ¬ H.Adj ((p r).f a) ((p s).f b) := by
    have hlt : ∀ {r s : ℕ}, r < s → ∀ a : Set.Iio (p r).stop, ∀ b : Set.Iio (p s).stop,
        ¬ H.Adj ((p r).f a) ((p s).f b) := by
      intro r s hrs a b
      have ha := (later r a).trans_le (thresholds (Nat.succ_le_of_lt hrs))
      exact (hgood (threshold s).val (threshold s).property s).choose_spec
        b ((p r).f a) ((threshold r).property.trans ((p r).lower a)) ha
    rcases lt_trichotomy r s with h | h | h
    · exact hlt h a b
    · exact (hrs h).elim
    · exact fun hxy => hlt h b a hxy.symm
  let bounds (k : D) : L :=
    if h : k.2 < (p k.1).stop then ((p k.1).f ⟨k.2, h⟩).level else base
  let high := max (ordinalAbove hcD bounds) (ordinalAbove hcNat fun r => (threshold r).val)
  have older (r : ℕ) (a : Set.Iio (p r).stop) : ((p r).f a).level < high := by
    apply lt_of_lt_of_le _ (le_max_left _ _)
    have ha : a.val < (p r).stop := a.property
    simpa only [bounds, Prod.fst, Prod.snd, dite_eq_left ha] using
      lt_ordinalAbove hcD bounds (r, a.val)
  let slots : Set D := {k | k.2 < (p k.1).stop ∧ G.Adj k.2 (p k.1).stop}
  let source (k : slots) : X := (p k.val.1).f ⟨k.val.2, k.property.1⟩
  let root : Node L D := WType.mk (high, slots) fun k => (source k).val
  have legal : root.Valid := by
    refine ⟨fun k => older k.val.1 ⟨k.val.2, k.property.1⟩, ?_⟩
    intro k l j hkl hkj hlj
    have h₁ : k.val.1 = l.val.1 := by
      by_contra hn
      exact separate hn ⟨_, k.property.1⟩ ⟨_, l.property.1⟩ hkl
    have h₂ : k.val.1 = j.val.1 := by
      by_contra hn
      exact separate hn ⟨_, k.property.1⟩ ⟨_, j.property.1⟩ hkj
    obtain ⟨⟨r, a⟩, ha, ea⟩ := k
    obtain ⟨⟨s, b⟩, hb, eb⟩ := l
    obtain ⟨⟨t, d⟩, hd, ed⟩ := j
    change r = s at h₁
    change r = t at h₂
    subst s t
    exact fourEdgesImpossible hG
      (((p r).adj ⟨a, ha⟩ ⟨b, hb⟩).mp hkl)
      (((p r).adj ⟨a, ha⟩ ⟨d, hd⟩).mp hkj) ea
      (((p r).adj ⟨b, hb⟩ ⟨d, hd⟩).mp hlj) eb ed
  let x : X := ⟨root, legal⟩
  let r := χ x
  apply (p r).noNext x
  · exact (lt_ordinalAbove hcNat (fun r => (threshold r).val) r).le.trans (le_max_right _ _)
  · rfl
  · exact older r
  · intro a
    constructor
    · intro he
      obtain ⟨k, hk⟩ := adj_lowerEdge (older r a) he
      have hx : (p k.val.1).f ⟨k.val.2, k.property.1⟩ = (p r).f a := Subtype.ext hk
      have hr : k.val.1 = r := ((p k.val.1).hue _).symm.trans
        ((congrArg χ hx).trans ((p r).hue a))
      obtain ⟨⟨s, a₀⟩, ha₀, e₀⟩ := k
      change s = r at hr
      subst s
      have heq : (⟨a₀, ha₀⟩ : Set.Iio (p r).stop) = a :=
        (p r).increasing.injective (congrArg Vertex.level hx)
      exact (congrArg Subtype.val heq) ▸ e₀
    · intro ha
      exact Or.inl ⟨⟨(r, a.val), a.property, ha⟩, rfl⟩

end W868.CountableHK

#print axioms W868.CountableHK.smallRamsey
