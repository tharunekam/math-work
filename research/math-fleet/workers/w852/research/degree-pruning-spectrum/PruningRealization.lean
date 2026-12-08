import DegreePruning

/-!
Realizing transfinite degree ranks on a forest of finite words.
A single graph works at all infinite thresholds up to the size of its alphabet of copies.
-/

namespace DegreePruning

open Cardinal Ordinal Set
open scoped Cardinal

variable {V L B : Type}

theorem layer_of_ranking (κ : Cardinal) (N : V → Set V) (rank : V → Ordinal)
    (test : ∀ a v, a ≤ rank v →
      (κ ≤ #(N v ∩ {w | a ≤ rank w} : Set V) ↔ a < rank v)) (a : Ordinal) :
    layer κ N Set.univ a = {v | a ≤ rank v} := by
  induction a using Ordinal.limitRecOn with
  | zero =>
    ext v
    simp [zero_layer]
  | add_one a ih =>
    rw [successor_layer, ih]
    ext v
    change (a ≤ rank v ∧ κ ≤ #(N v ∩ {w | a ≤ rank w} : Set V)) ↔ a+1 ≤ rank v
    constructor
    · rintro ⟨ha,hκ⟩
      exact Order.succ_le_of_lt ((test a v ha).mp hκ)
    · intro hs
      have h := (Order.lt_succ a).trans_le hs
      exact ⟨h.le,(test a v h.le).mpr h⟩
  | limit a lim ih =>
    rw [limit_layer κ N Set.univ lim]
    ext v
    rw [Set.mem_iInter]
    change (∀ b : Set.Iio a, v ∈ layer κ N Set.univ b) ↔ a ≤ rank v
    constructor
    · intro h
      by_contra! short
      let b : Set.Iio a := ⟨rank v + 1,lim.succ_lt short⟩
      have hb := h b
      rw [ih b.val b.property] at hb
      exact (not_lt_of_ge (show b.val ≤ rank v from hb)) (Order.lt_succ (rank v))
    · intro ha b
      rw [ih b.val b.property]
      exact b.property.le.trans ha

def label (root : L) : List (L × B) → L
  | [] => root
  | p :: _ => p.1

def child (r : L → Ordinal) (root : L) (p q : List (L × B)) : Prop :=
  ∃ j : L, ∃ b : B, q = (j,b) :: p ∧ r j < r (label root p)

def wordNeighbors (r : L → Ordinal) (root : L) (p : List (L × B)) : Set (List (L × B)) :=
  {q | child r root p q ∨ child r root q p}

theorem unique_parent {r : L → Ordinal} {root : L} {p q s : List (L × B)}
    (hp : child r root p s) (hq : child r root q s) : p = q := by
  obtain ⟨i,b,e,_⟩ := hp
  obtain ⟨j,c,f,_⟩ := hq
  exact List.cons.inj (e.symm.trans f) |>.2

theorem child_length {r : L → Ordinal} {root : L} {p q : List (L × B)}
    (h : child r root p q) : p.length < q.length := by
  obtain ⟨j,b,rfl,_⟩ := h
  simp

theorem child_rank {r : L → Ordinal} {root : L} {p q : List (L × B)}
    (h : child r root p q) : r (label root q) < r (label root p) := by
  obtain ⟨j,b,rfl,hr⟩ := h
  exact hr

/-- Unique-parent forests with increasing natural depth and decreasing ordinal
labels on child edges have no injective infinite walk in either direction. -/
theorem oriented_forest_rayless (C : V → V → Prop) (depth : V → ℕ) (rank : V → Ordinal)
    (unique : ∀ {u v w}, C u w → C v w → u = v)
    (up : ∀ {v w}, C v w → depth v < depth w)
    (down : ∀ {v w}, C v w → rank w < rank v) :
    ¬ ∃ f : ℕ → V, Function.Injective f ∧ ∀ n, C (f n) (f (n+1)) ∨ C (f (n+1)) (f n) := by
  rintro ⟨f,inj,walk⟩
  obtain ⟨_,⟨k,rfl⟩,least⟩ := (wellFounded_lt : WellFounded ((· < ·) : ℕ → ℕ → Prop)).has_min
    (Set.range fun n => depth (f n)) ⟨_,⟨0,rfl⟩⟩
  have first : C (f k) (f (k+1)) := (walk k).resolve_right (fun back =>
    least _ ⟨k+1,rfl⟩ (up back))
  have forward (n : ℕ) : C (f (k+n)) (f (k+n+1)) := by
    induction n with
    | zero => simpa using first
    | succ n ih =>
      obtain right | back := walk (k+n+1)
      · exact right
      · have eq := inj (unique ih back)
        omega
  obtain ⟨_,⟨n,rfl⟩,minimal⟩ := (wellFounded_lt : WellFounded ((· < ·) : Ordinal → Ordinal → Prop)).has_min
    (Set.range fun i => rank (f (k+i))) ⟨_,⟨0,rfl⟩⟩
  exact minimal _ ⟨n+1,rfl⟩ (down (forward n))

theorem word_rayless (r : L → Ordinal) (root : L) :
    ¬ ∃ f : ℕ → List (L × B), Function.Injective f ∧
      ∀ n, f (n+1) ∈ wordNeighbors r root (f n) :=
  oriented_forest_rayless (child r root) List.length (fun v => r (label root v))
    (fun h k => unique_parent h k) (fun h => child_length h) (fun h => child_rank h)

def word_graph (r : L → Ordinal) (root : L) : SimpleGraph (List (L × B)) where
  Adj p q := q ∈ wordNeighbors r root p
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun v h => (lt_irrefl v.length) (child_length (h.elim id id))⟩

theorem word_profile (κ : Cardinal) (hi : ℵ₀ ≤ κ) (copies : κ ≤ #B)
    (r : L → Ordinal) (root : L) (fills : ∀ j a, a < r j → ∃ i, r i = a) (a : Ordinal) :
    layer κ (wordNeighbors (B := B) r root) Set.univ a = {v | a ≤ r (label root v)} := by
  apply layer_of_ranking
  intro ξ v hv
  constructor
  · intro large
    by_contra! h
    have same := le_antisymm h hv
    have subset : (wordNeighbors r root v ∩ {w | ξ ≤ r (label root w)} : Set (List (L × B))) ⊆
        {v.tail} := by
      intro w hw
      obtain lower | higher := hw.1
      · exact ((child_rank lower).not_ge (same.trans_le hw.2)).elim
      · obtain ⟨j,b,e,_⟩ := higher
        have eq : v.tail = w := congrArg List.tail e
        exact Set.mem_singleton_iff.mpr eq.symm
    have card := large.trans (Cardinal.mk_le_mk_of_subset subset)
    rw [Cardinal.mk_singleton] at card
    exact (Cardinal.one_lt_aleph0.trans_le hi).not_ge card
  · intro h
    obtain ⟨j,hj⟩ := fills (label root v) ξ h
    let tall : Set (List (L × B)) := wordNeighbors r root v ∩ {w | ξ ≤ r (label root w)}
    let ins (b : B) : ↥tall :=
      ⟨(j,b)::v,Or.inl ⟨j,b,rfl,hj.trans_lt h⟩,hj.ge⟩
    have hinj : Function.Injective ins := by
      intro b c eq
      have e := congrArg (fun w : ↥tall => w.val) eq
      change (j,b)::v = (j,c)::v at e
      exact congrArg Prod.snd (List.cons.inj e).1
    exact copies.trans (Cardinal.mk_le_of_injective hinj)

theorem realizes_ordinal (δ : Ordinal) (hδ : 0 < δ) (κ : Cardinal) (hi : ℵ₀ ≤ κ)
    (copies : κ ≤ #B) :
    ∃ G : SimpleGraph (List (δ.ToType × B)),
      (¬ ∃ f : ℕ → List (δ.ToType × B), Function.Injective f ∧
        ∀ n, G.Adj (f n) (f (n+1))) ∧
      layer κ G.neighborSet Set.univ δ = ∅ ∧
      ∀ a < δ, (layer κ G.neighborSet Set.univ a).Nonempty := by
  classical
  let rel : δ.ToType → δ.ToType → Prop := (· < ·)
  let r := Ordinal.typein rel
  have upto : Ordinal.type rel = δ := Ordinal.type_toType δ
  have below (j : δ.ToType) : r j < δ := (Ordinal.typein_lt_type rel j).trans_eq upto
  have onto (a : Ordinal) (ha : a < δ) : ∃ i, r i = a :=
    Ordinal.typein_surj rel (ha.trans_eq upto.symm)
  obtain ⟨root,_⟩ := onto 0 hδ
  have covers (j : δ.ToType) (a : Ordinal) (h : a < r j) := onto a (h.trans (below j))
  let G : SimpleGraph (List (δ.ToType × B)) := word_graph r root
  refine ⟨G,word_rayless r root,?_,?_⟩
  · change layer κ (wordNeighbors r root) Set.univ δ = _
    rw [word_profile κ hi copies r root covers δ]
    exact Set.eq_empty_iff_forall_notMem.mpr (fun x hx => (below (label root x)).not_ge hx)
  · intro a ha
    change (layer κ (wordNeighbors r root) Set.univ a).Nonempty
    rw [word_profile κ hi copies r root covers a]
    obtain ⟨i,eq⟩ := onto a ha
    have nz : Nonempty B := Cardinal.mk_ne_zero_iff.mp (ne_of_gt (Cardinal.aleph0_pos.trans_le (hi.trans copies)))
    obtain ⟨b⟩ := nz
    exact ⟨[(i,b)],eq.ge⟩

end DegreePruning
