import W868Draft.TracePrecolouring

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

namespace W868.HistoryEdgeLists

open SimpleGraph W868.TracePrecolouring

variable {T A W V : Type*}

/-- A labelled edge must differ from one of its two vertex labels. -/
def Adapted (G : SimpleGraph T) (q : T → T → ℕ) (a : T → ℕ) : Prop :=
  ∀ x y, G.Adj x y → a x = q x y → a y = q x y → False

private def skip (j v : ℕ) : ℕ := if v < j then v else v+1

private def erase (j v : ℕ) : ℕ := if v < j then v else v-1

private theorem skip_ne (j v : ℕ) : skip j v ≠ j := by
  unfold skip
  split <;> omega

private theorem skip_erase {j v : ℕ} (ne : v ≠ j) : skip j (erase j v) = v := by
  by_cases h : v < j
  · simp [erase, skip, h]
  · have after : ¬ v - 1 < j := by omega
    simp [erase, skip, h, after] <;> omega

/-- A guard assignment extends over every private matching and relabelled rim. -/
def Pin (G : SimpleGraph T) (q : T → T → ℕ) (n : ℕ) (guard : A → ℕ) : Prop :=
  ∀ j, j ≠ n → ∀ e : T ↪ A, ∃ a : T → ℕ,
    Adapted G (fun x y => skip j (q x y)) a ∧
    ∀ t, guard (e t) = j → a t ≠ j

theorem constant_pin (G : SimpleGraph T) (q : T → T → ℕ) (n : ℕ) :
    Pin G q n (fun _ : A => n) := by
  intro j jn _
  refine ⟨fun _ => j, ?_, fun _ bad => (jn bad.symm).elim⟩
  intro x y _ eq _
  exact skip_ne j (q x y) eq.symm

theorem pin_excludes_fibre (G : SimpleGraph T) (q : T → T → ℕ)
    (hard : ∀ a, ¬ Adapted G q a) {n j : ℕ} {g : A → ℕ}
    (p : Pin G q n g) (jn : j ≠ n) (e : T ↪ A) :
    ¬ ∀ t, g (e t) = j := by
  intro same
  obtain ⟨a, safe, matched⟩ := p j jn e
  have ne (t : T) : a t ≠ j := matched t (same t)
  apply hard (fun t => erase j (a t))
  intro x y edge left right
  exact safe x y edge ((skip_erase (ne x)).symm.trans (congrArg (skip j) left))
    ((skip_erase (ne y)).symm.trans (congrArg (skip j) right))

/-- The diagonal argument gives a monochromatic embedded T in a function space
for every colouring by the coordinate indices, including a pair of spoke colours. -/
theorem rich_functions (I T : Type*) (label : (I → T) → I) :
    ∃ i : I, ∃ e : T ↪ (I → T), ∀ t, label (e t) = i := by
  classical
  have good : ∃ i : I, ∀ t : T, ∃ a : I → T, label a = i ∧ a i = t := by
    by_contra fail
    have bad (i : I) : ∃ t : T, ∀ a : I → T, label a = i → a i ≠ t := by
      by_contra no
      apply fail
      refine ⟨i, fun t => ?_⟩
      by_contra missing
      exact no ⟨t, fun a hi eq => missing ⟨a,hi,eq⟩⟩
    choose miss avoids using bad
    exact avoids (label miss) miss rfl rfl
  obtain ⟨i, full⟩ := good
  choose sectionValue colour coordinate using full
  refine ⟨i, ⟨sectionValue, ?_⟩, colour⟩
  intro x y eq
  exact (coordinate x).symm.trans ((congrFun eq i).trans (coordinate y))

theorem shared_guard (G : SimpleGraph T) (q : T → T → ℕ)
    (hard : ∀ a, ¬ Adapted G q a) {n : ℕ} {g h : ((ℕ × ℕ) → T) → ℕ}
    (p : Pin G q n g) (p' : Pin G q n h) (t₀ : T) :
    ∃ a, g a = n ∧ h a = n := by
  obtain ⟨pair,e,monochrome⟩ := rich_functions (ℕ × ℕ) T (fun x => (g x,h x))
  have left (t : T) : g (e t) = pair.1 := congrArg Prod.fst (monochrome t)
  have right (t : T) : h (e t) = pair.2 := congrArg Prod.snd (monochrome t)
  have fst : pair.1 = n := by
    by_contra ne
    exact pin_excludes_fibre G q hard p ne e left
  have snd : pair.2 = n := by
    by_contra ne
    exact pin_excludes_fibre G q hard p' ne e right
  exact ⟨e t₀, (left t₀).trans fst, (right t₀).trans snd⟩

/-- Spokes avoid conflicts at a single exterior vertex. -/
def EndOK (H : SimpleGraph (W ⊕ V)) (d : W → W → ℕ) (a : W → V → ℕ) : Prop :=
  ∀ w z v, H.Adj (.inl w) (.inl z) → H.Adj (.inl w) (.inr v) →
    H.Adj (.inl z) (.inr v) → a w v = d w z → a z v = d w z → False

/-- Each earlier common neighbour places one restriction on a later edge. -/
def PairOK (H : SimpleGraph (W ⊕ V)) (b : V → V → ℕ) (a : W → V → ℕ) : Prop :=
  ∀ u v w, H.Adj (.inr u) (.inr v) → H.Adj (.inl w) (.inr u) →
    H.Adj (.inl w) (.inr v) → a w u = b u v → a w v = b u v → False

def combine (d : W → W → ℕ) (b : V → V → ℕ) (a : W → V → ℕ) :
    W ⊕ V → W ⊕ V → ℕ
  | .inl w, .inl z => d w z
  | .inl w, .inr v => a w v
  | .inr v, .inl w => a w v
  | .inr u, .inr v => b u v

theorem good_combine_iff (H : SimpleGraph (W ⊕ V)) (d : W → W → ℕ)
    (b : V → V → ℕ) (a : W → V → ℕ) :
    Good H (combine d b a) ↔ Good (H.comap Sum.inl) d ∧ Good (H.comap Sum.inr) b ∧
      EndOK H d a ∧ PairOK H b a := by
  constructor
  · intro whole
    refine ⟨⟨fun x y => whole.sym (.inl x) (.inl y), ?_⟩,
      ⟨fun x y => whole.sym (.inr x) (.inr y), ?_⟩, ?_, ?_⟩
    · intro x y z n
      exact whole.noTri (.inl x) (.inl y) (.inl z) n
    · intro x y z n
      exact whole.noTri (.inr x) (.inr y) (.inr z) n
    · intro w z v wz wv zv wEq zEq
      exact whole.noTri (.inl w) (.inl z) (.inr v) _ wz wv zv rfl wEq zEq
    · intro u v w uv wu wv uEq vEq
      exact whole.noTri (.inr u) (.inr v) (.inl w) _ uv wu.symm wv.symm rfl uEq vEq
  · rintro ⟨old, later, ends, pairs⟩
    refine ⟨?_, ?_⟩
    · intro x y
      cases x <;> cases y
      · exact old.sym _ _
      · rfl
      · rfl
      · exact later.sym _ _
    · intro x y z n xy xz yz first second third
      cases x with
      | inl w =>
        cases y with
        | inl k =>
          cases z with
          | inl l => exact old.noTri w k l n xy xz yz first second third
          | inr v => exact ends w k v xy xz yz (second.trans first.symm) (third.trans first.symm)
        | inr u =>
          cases z with
          | inl k => exact ends w k u xz xy yz.symm (first.trans second.symm) (third.trans second.symm)
          | inr v => exact pairs u v w yz xy xz (first.trans third.symm) (second.trans third.symm)
      | inr u =>
        cases y with
        | inl w =>
          cases z with
          | inl k => exact ends w k u yz xy.symm xz.symm (first.trans third.symm) (second.trans third.symm)
          | inr v => exact pairs u v w xz xy.symm yz (first.trans second.symm) (third.trans second.symm)
        | inr v =>
          cases z with
          | inl w => exact pairs u v w xy xz.symm yz.symm (second.trans first.symm) (third.trans first.symm)
          | inr t => exact later.noTri u v t n xy xz yz first second third

/-- The pins force the forbidden colours, and a single canonical assignment suffices
for all permissible exterior edge colourings. -/
theorem exact_lists (H : SimpleGraph (W ⊕ V)) (d : W → W → ℕ)
    (old : Good (H.comap Sum.inl) d) (forbid : V → V → ℕ → Prop)
    (necessary : ∀ a, EndOK H d a → ∀ u v n, H.Adj (.inr u) (.inr v) →
      forbid u v n → ∃ w, H.Adj (.inl w) (.inr u) ∧ H.Adj (.inl w) (.inr v) ∧
        a w u = n ∧ a w v = n)
    (canonical : ∃ a, EndOK H d a ∧ ∀ u v w, H.Adj (.inr u) (.inr v) →
      H.Adj (.inl w) (.inr u) → H.Adj (.inl w) (.inr v) → a w u = a w v →
        forbid u v (a w u)) (b : V → V → ℕ) :
    (∃ a, Good H (combine d b a)) ↔ Good (H.comap Sum.inr) b ∧
      ∀ u v, H.Adj (.inr u) (.inr v) → ¬ forbid u v (b u v) := by
  constructor
  · rintro ⟨a,good⟩
    obtain ⟨_,outside,ends,pairs⟩ := (good_combine_iff H d b a).mp good
    refine ⟨outside, ?_⟩
    intro u v uv blocked
    obtain ⟨w,wu,wv,un,vn⟩ := necessary a ends u v _ uv blocked
    exact pairs u v w uv wu wv un vn
  · rintro ⟨outside,allowed⟩
    obtain ⟨a,ends,cert⟩ := canonical
    refine ⟨a,(good_combine_iff H d b a).mpr ⟨old,outside,ends,?_⟩⟩
    intro u v w uv wu wv un vn
    have blocked := cert u v w uv wu wv (un.trans vn.symm)
    exact allowed u v uv (un ▸ blocked)

end W868.HistoryEdgeLists

#print axioms W868.HistoryEdgeLists.constant_pin
#print axioms W868.HistoryEdgeLists.pin_excludes_fibre
#print axioms W868.HistoryEdgeLists.rich_functions
#print axioms W868.HistoryEdgeLists.shared_guard
#print axioms W868.HistoryEdgeLists.good_combine_iff
#print axioms W868.HistoryEdgeLists.exact_lists
