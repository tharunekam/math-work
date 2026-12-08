import DegreePruning

/-! A finite path game for iterated degree layers of any neighborhood system. -/

namespace DegreePruning

open Cardinal Ordinal Set
open scoped Cardinal

variable {V : Type}

/-- At a move the opponent specifies fewer than κ forbidden vertices. The
walker must choose an allowed neighbor before the next forbidden set is known. -/
def wins (κ : Cardinal) (N : V → Set V) : ℕ → V → Prop
  | 0, _ => True
  | n+1, v => ∀ B : Set V, #B < κ → ∃ w ∈ N v, w ∉ B ∧ wins κ N n w

private theorem shorten (κ : Cardinal) (N : V → Set V) (n : ℕ) :
    ∀ v, wins κ N (n+1) v → wins κ N n v := by
  induction n with
  | zero => exact fun _ _ => True.intro
  | succ n ih =>
    intro v play B small
    obtain ⟨w,edge,fresh,tail⟩ := play B small
    exact ⟨w,edge,fresh,ih w tail⟩

theorem large_iff_escapes {κ : Cardinal} (S : Set V) :
    κ ≤ #S ↔ ∀ B : Set V, #B < κ → ∃ w ∈ S, w ∉ B := by
  constructor
  · intro large B small
    by_contra! trapped
    exact small.not_ge (large.trans (Cardinal.mk_le_mk_of_subset (fun x hx => trapped x hx)))
  · intro escape
    by_contra! small
    obtain ⟨w,inside,outside⟩ := escape S small
    exact outside inside

/-- The responder can meet every adaptive sequence of forbidden sets
through n moves exactly at the vertices surviving n pruning steps. -/
theorem wins_iff_layer (κ : Cardinal) (N : V → Set V) (n : ℕ) :
    ∀ v, wins κ N n v ↔ v ∈ layer κ N Set.univ (n : Ordinal) := by
  induction n with
  | zero =>
    intro v
    simp [wins,zero_layer]
  | succ n ih =>
    intro v
    rw [Nat.cast_succ,successor_layer]
    change wins κ N (n+1) v ↔
      v ∈ layer κ N Set.univ (n : Ordinal) ∧ κ ≤ #(N v ∩ layer κ N Set.univ (n : Ordinal) : Set V)
    constructor
    · intro play
      refine ⟨(ih v).mp (shorten κ N n v play),(large_iff_escapes _).mpr ?_⟩
      intro B small
      obtain ⟨w,edge,fresh,tail⟩ := play B small
      exact ⟨w,⟨edge,(ih w).mp tail⟩,fresh⟩
    · rintro ⟨_,many⟩ B small
      obtain ⟨w,⟨edge,live⟩,fresh⟩ := (large_iff_escapes _).mp many B small
      exact ⟨w,edge,fresh,(ih w).mpr live⟩

/-- The responder can keep a simple path disjoint from any fixed small
obstacle, by also avoiding every previously visited vertex on each move. -/
theorem simple_path_avoiding {κ : Cardinal} (inf : ℵ₀ ≤ κ) (N : V → Set V) (n : ℕ) :
    ∀ v, wins κ N n v → ∀ B : Set V, #B < κ → v ∉ B →
      ∃ t : List V, t.length = n ∧ (v :: t).Nodup ∧
        List.IsChain (fun x y => y ∈ N x) (v :: t) ∧
        ∀ w ∈ v :: t, w ∉ B := by
  induction n with
  | zero =>
    intro v _ B _ fresh
    exact ⟨[],rfl,by simp,.singleton v,by simpa using fresh⟩
  | succ n ih =>
    intro v play B small fresh
    have small' : #(insert v B : Set V) < κ :=
      Cardinal.mk_insert_le.trans_lt
        (Cardinal.add_lt_of_lt inf small (Cardinal.one_lt_aleph0.trans_le inf))
    obtain ⟨w,edge,allowed,tail⟩ := play (insert v B) small'
    obtain ⟨t,len,distinct,chain,safe⟩ := ih w tail (insert v B) small' allowed
    refine ⟨w::t,by simp [len],List.nodup_cons.mpr ⟨?_,distinct⟩,
      List.isChain_cons_cons.mpr ⟨edge,chain⟩,?_⟩
    · intro old
      exact safe v old (Set.mem_insert v B)
    · intro x seen
      rcases List.mem_cons.mp seen with rfl | rest
      · exact fresh
      · exact fun hx => safe x rest (Set.mem_insert_of_mem _ hx)

end DegreePruning

#print axioms DegreePruning.large_iff_escapes
#print axioms DegreePruning.wins_iff_layer
#print axioms DegreePruning.simple_path_avoiding
