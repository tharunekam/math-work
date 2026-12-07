import W868Draft.KomjathOffsetArithmetic

set_option autoImplicit false
set_option warningAsError true

namespace W868.KomjathClique

universe u v w

/-- Strictly increasing rows with exactly t+1 entries. -/
abbrev FiniteRow (t : ℕ) (A : Type u) [LinearOrder A] :=
  {x : Fin (t+1) → A // StrictMono x}

/-- Extending the row by its last value allows the finite inequalities to use natural indices. -/
def entry {t : ℕ} {A : Type u} [LinearOrder A] (x : FiniteRow t A) (j : ℕ) : A :=
  x.val ⟨min j t, Nat.lt_succ_of_le (Nat.min_le_right j t)⟩

theorem mono_entry {t : ℕ} {A : Type u} [LinearOrder A] (x : FiniteRow t A) :
    Monotone (entry x) := by
  intro i j h
  apply x.property.monotone
  exact min_le_min_right t h

def Forward {t : ℕ} {A : Type u} [LinearOrder A] {V : Type v} (G : SimpleGraph V)
    (index : V ↪ ℕ) (B : ℕ) (x y : FiniteRow t A) : Prop :=
  ∃ (d : ℕ) (a b : V), G.Adj a b ∧ (d : ℤ) = gap B (index a) (index b) ∧
    Interlaces (t+1) d (entry x) (entry y)

/-- The undirected graph of permitted offsets on genuine finite increasing tuples. -/
def tupleGraph {A : Type u} [LinearOrder A] {V : Type v} (G : SimpleGraph V)
    (index : V ↪ ℕ) (B t : ℕ) : SimpleGraph (FiniteRow t A) :=
  SimpleGraph.fromRel (Forward G index B)

private theorem first_lt {t : ℕ} {A : Type u} [LinearOrder A] {V : Type v}
    {G : SimpleGraph V} {index : V ↪ ℕ} {B : ℕ} {x y : FiniteRow t A}
    (h : Forward G index B x y) : entry x 0 < entry y 0 := by
  obtain ⟨d, _, _, _, _, rel⟩ := h
  have shifted : entry x d < entry y 0 := by
    simpa only [Nat.add_zero] using rel.2.1 0 (by simpa only [Nat.add_zero] using rel.1)
  exact (mono_entry x (Nat.zero_le d)).trans_lt shifted

theorem forward_of_adj {t : ℕ} {A : Type u} [LinearOrder A] {V : Type v}
    {G : SimpleGraph V} {index : V ↪ ℕ} {B : ℕ} {x y : FiniteRow t A}
    (edge : (tupleGraph G index B t).Adj x y) (lt : entry x 0 < entry y 0) :
    Forward G index B x y := by
  exact edge.2.resolve_right (fun rev => (not_lt_of_gt lt) (first_lt rev))

theorem unique_offset {A : Type u} [LinearOrder A] {x y : ℕ → A} {t d e : ℕ}
    (mx : Monotone x) (hd : Interlaces t d x y) (he : Interlaces t e x y) : d = e := by
  have ban {a b : ℕ} (ha : Interlaces t a x y) (hb : Interlaces t b x y) (lt : a < b) :
      False := by
    have step : a + 1 < t := lt_of_le_of_lt lt hb.1
    have hi : y 0 < x (a+1) := by simpa only [Nat.add_zero] using ha.2.2 0 (by simpa only [Nat.add_zero] using step)
    have lo : x b < y 0 := by simpa only [Nat.add_zero] using hb.2.1 0 (by simpa only [Nat.add_zero] using hb.1)
    exact (not_lt_of_ge (mx lt)) (lo.trans hi)
  exact le_antisymm (le_of_not_gt (ban he hd)) (le_of_not_gt (ban hd he))

/-- A nonzero role distance determines both of its oriented base labels. -/
theorem gap_injective_pair {B a b c d : ℕ} (base : 4 ≤ B) (cd : c ≠ d)
    (eq : gap B a b = gap B c d) : a = c ∧ b = d := by
  let k := a+b+c+d+1
  have kb : k ≠ b := by dsimp [k]; omega
  have ak : a ≠ k := by dsimp [k]; omega
  have ck : c ≠ k := by dsimp [k]; omega
  have relation : gap B c d - gap B k b = gap B a k := by
    rw [← eq]
    unfold gap
    ring
  rcases natural_fork base cd kb ak relation with h | h
  · exact (ck h.1).elim
  · exact ⟨h.2.1, h.1.symm⟩

/-- Without the room bound, the unrestricted three-row formula fails even for length two. -/
theorem short_row_counterexample :
    Interlaces 2 1 (fun j => 0+j) (fun j => 2+j) ∧
    Interlaces 2 1 (fun j => 2+j) (fun j => 4+j) ∧
    Interlaces 2 1 (fun j => 0+j) (fun j => 4+j) ∧
    ¬ ((1 : ℕ) = 1+1 ∨ (1 : ℕ) = 1+1+1) := by
  have chain (a b : ℕ) (h : a+1 < b) : Interlaces 2 1 (fun j => a+j) (fun j => b+j) := by
    refine ⟨by decide, ?_, ?_⟩ <;> intro j hj <;> dsimp <;> omega
  exact ⟨chain 0 2 (by decide), chain 2 4 (by decide), chain 0 4 (by decide), by decide⟩

private theorem offset_room {B M d a b : ℕ} (base : 4 ≤ B) (cap : weight B a ≤ M)
    (eq : (d : ℤ) = gap B a b) : d + 4 ≤ M := by
  have hp : 0 < B^b := pow_pos (by omega) _
  have hb : B ≤ weight B b := by
    rw [weight, pow_succ]
    have one : 1 ≤ B^b := by omega
    simpa only [one_mul] using Nat.mul_le_mul_right B one
  unfold gap at eq
  omega

def SignedClique {J : Type w} [LinearOrder J] {V : Type v} {A : Type u} [LinearOrder A]
    {t : ℕ} (G : SimpleGraph V) (index : V ↪ ℕ) (B : ℕ)
    (anchor : FiniteRow t A) (row : J → FiniteRow t A) : Prop :=
    ∃ (f : Option J → V) (s : ℤ), CompleteMap G f ∧ (s = 1 ∨ s = -1) ∧
      (∀ i d, Interlaces (t+1) d (entry anchor) (entry (row i)) →
        (d : ℤ) = s * gap B (index (f (some i))) (index (f none))) ∧
      (∀ i j, i < j → ∀ d, Interlaces (t+1) d (entry (row i)) (entry (row j)) →
        (d : ℤ) = s * gap B (index (f (some j))) (index (f (some i))))

/-- Every finite increasing-minimum enumeration of a clique has a base clique
with a single common sign. The equations apply to every pair's actual offset. -/
theorem signed_graph_reflection {J : Type w} [LinearOrder J] {V : Type v} {A : Type u}
    [LinearOrder A] {B t M : ℕ} (G : SimpleGraph V) (index : V ↪ ℕ) (base : 4 ≤ B)
    (upper : ∀ a, weight B (index a) ≤ M) (length : 2*M ≤ t+1)
    (anchor : FiniteRow t A) (row : J → FiniteRow t A) (q : J)
    (first : ∀ i, entry anchor 0 < entry (row i) 0) (sorted : StrictMono (fun i => entry (row i) 0))
    (clique : CompleteMap (tupleGraph G index B t) (fan anchor row)) :
    SignedClique G index B anchor row := by
  classical
  have ray (i : J) : Forward G index B anchor (row i) :=
    forward_of_adj (clique none (some i) (by simp)) (first i)
  choose rank pos neg rays values radial using ray
  have pair (i j : J) (lt : i < j) : Forward G index B (row i) (row j) :=
    forward_of_adj (clique (some i) (some j) (by simpa using lt.ne)) (sorted lt)
  have small (i : J) : rank i + 4 ≤ M := offset_room base (upper (pos i)) (values i)
  have inside (i : J) : rank i + 1 < t+1 := by have := small i; omega
  have roles (i j : J) (lt : i < j) :
      ∃ (d : ℕ) (a b : V), G.Adj a b ∧ (d : ℤ) = gap B (index a) (index b) ∧
      Interlaces (t+1) d (entry (row i)) (entry (row j)) ∧ rank i + d + 2 < t+1 := by
    obtain ⟨d, a, b, adj, eq, rel⟩ := pair i j lt
    have he := offset_room base (upper a) eq
    have hi := small i
    exact ⟨d, a, b, adj, eq, rel, by omega⟩
  have distance (i j : J) (lt : i < j) (d : ℕ)
      (rel : Interlaces (t+1) d (entry (row i)) (entry (row j))) :
      (d : ℤ) = (rank j : ℤ) - (rank i : ℤ) := by
    obtain ⟨e, a, b, _, eq, rel', space⟩ := roles i j lt
    have de := unique_offset (mono_entry (row i)) rel rel'
    have add := no_carry (by omega : 2 ≤ B) (base_dvd_offset (values i))
      (base_dvd_offset eq) (base_dvd_offset (values j))
      (offset_add_or_succ (mono_entry anchor) space (inside j) (radial i) rel' (radial j))
    omega
  have finish (f : Option J → V) (s : ℤ) (hc : CompleteMap G f) (hs : s = 1 ∨ s = -1)
      (eq : ∀ i, (rank i : ℤ) = s * gap B (index (f (some i))) (index (f none))) :
      SignedClique G index B anchor row := by
    refine ⟨f, s, hc, hs, ?_, ?_⟩
    · intro i d hd
      rw [unique_offset (mono_entry anchor) hd (radial i)]
      exact eq i
    · intro i j lt d hd
      rw [distance i j lt d hd]
      have hi := eq i
      have hj := eq j
      unfold gap at hi hj ⊢
      linear_combination hj - hi
  rcases interlaced_reflection base G index pos neg q (entry anchor) (mono_entry anchor)
      (fun i => entry (row i)) rank rays values radial inside roles with ⟨h, hc⟩ | ⟨h, hc⟩
  · apply finish (fan (pos q) neg) (-1) hc (Or.inr rfl)
    intro i
    change (rank i : ℤ) = -1 * gap B (index (neg i)) (index (pos q))
    have v := values i
    rw [h i] at v
    unfold gap at v ⊢
    linarith
  · apply finish (fan (neg q) pos) 1 hc (Or.inl rfl)
    intro i
    change (rank i : ℤ) = 1 * gap B (index (pos i)) (index (neg q))
    simpa only [one_mul, ← h i] using values i

/-- A finite clique with any original indexing projects injectively to the base graph.
The two-element case is included. Only nontriviality is needed to pick a second vertex. -/
theorem finite_graph_reflection {K : Type w} [Fintype K] [Nontrivial K] {V : Type v}
    {A : Type u} [LinearOrder A] {B t M : ℕ} (G : SimpleGraph V) (index : V ↪ ℕ)
    (base : 4 ≤ B) (upper : ∀ a, weight B (index a) ≤ M) (length : 2*M ≤ t+1)
    (rows : K → FiniteRow t A) (clique : CompleteMap (tupleGraph G index B t) rows) :
    ∃ f : K → V, Function.Injective f ∧ CompleteMap G f := by
  classical
  let value := fun i : K => entry (rows i) 0
  have inj : Function.Injective value := by
    intro i j eq
    by_contra ne
    rcases (clique i j ne).2 with h | h
    · exact (first_lt h).ne eq
    · exact (first_lt h).ne eq.symm
  obtain ⟨a, _, low⟩ := Finset.exists_min_image (Finset.univ : Finset K) value Finset.univ_nonempty
  let J := {j : K // j ≠ a}
  let _ : LinearOrder J := LinearOrder.lift' (fun j : J => value j.val)
    (fun _ _ h => Subtype.ext (inj h))
  let rest (j : J) := rows j.val
  have first (i : J) : entry (rows a) 0 < entry (rest i) 0 :=
    lt_of_le_of_ne (low i.val (Finset.mem_univ _)) (fun h => i.property (inj h).symm)
  have sorted : StrictMono (fun i : J => entry (rest i) 0) := fun _ _ h => h
  let e : Option J ≃ K := Equiv.optionSubtypeNe a
  have apply_e (i : Option J) : fan (rows a) rest i = rows (e i) := by
    cases i <;> rfl
  have sub : CompleteMap (tupleGraph G index B t) (fan (rows a) rest) := by
    intro i j h
    rw [apply_e i, apply_e j]
    exact clique _ _ (fun h' => h (e.injective h'))
  obtain ⟨b, ne⟩ := exists_ne a
  obtain ⟨f, _, hf, _, _, _⟩ := signed_graph_reflection G index base upper length
    (rows a) rest (⟨b,ne⟩ : J) first sorted sub
  have finalMap : CompleteMap G (fun i => f (e.symm i)) :=
    fun _ _ h => hf _ _ (fun h' => h (e.symm.injective h'))
  exact ⟨_, complete_injective finalMap, finalMap⟩

#print axioms finite_graph_reflection
#print axioms gap_injective_pair
#print axioms short_row_counterexample
#print axioms unique_offset
#print axioms signed_graph_reflection

end W868.KomjathClique
