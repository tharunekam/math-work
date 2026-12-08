import LocalPruningPersistence

/-! A finite path game for the degree layers of a rayless ordered graph. -/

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

namespace OrdinalRay

open Ordinal Cardinal Set SimpleGraph
open scoped Cardinal

/-- In every ordered copy of a missing principal type, the winning starts
for every finite game themselves have the full order type of the copy. -/
theorem missing_type_forces_adaptive_paths {V : Type} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (rayless : ¬ HasRay G) (η : Ordinal)
    {κ : Cardinal} (reg : κ.IsRegular) (eligible : κ ≤ (ω ^ η).card)
    (absent : ω ^ η ∉ independentSpectrum G)
    (e : (fun x y : (ω ^ η).ToType => x < y) ↪r (fun x y : V => x < y))
    (n : ℕ) :
    typeLT {v | DegreePruning.wins κ (G.comap e).neighborSet n v} = ω ^ η := by
  have same : {v | DegreePruning.wins κ (G.comap e).neighborSet n v} =
      DegreePruning.layer κ (G.comap e).neighborSet Set.univ (n : Ordinal) :=
    Set.ext (DegreePruning.wins_iff_layer κ (G.comap e).neighborSet n)
  rw [same]
  exact missing_principal_persists_on_every_copy G rayless η reg eligible absent e n

/-- A full-order-type set of roots works simultaneously for every obstacle
of size less than κ. Each root outside the obstacle starts a simple path of
the prescribed length entirely within the ordered copy. -/
theorem full_type_of_robust_simple_path_starts {V : Type} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (rayless : ¬ HasRay G) (η : Ordinal)
    {κ : Cardinal} (reg : κ.IsRegular) (eligible : κ ≤ (ω ^ η).card)
    (absent : ω ^ η ∉ independentSpectrum G)
    (e : (fun x y : (ω ^ η).ToType => x < y) ↪r (fun x y : V => x < y))
    (n : ℕ) :
    ∃ S : Set (ω ^ η).ToType, typeLT S = ω ^ η ∧
      ∀ v ∈ S, ∀ B : Set (ω ^ η).ToType, #B < κ → v ∉ B →
        ∃ t : List (ω ^ η).ToType, t.length = n ∧ (v :: t).Nodup ∧
          List.IsChain (fun x y => y ∈ (G.comap e).neighborSet x) (v :: t) ∧
          ∀ w ∈ v :: t, w ∉ B := by
  refine ⟨{v | DegreePruning.wins κ (G.comap e).neighborSet n v},
    missing_type_forces_adaptive_paths G rayless η reg eligible absent e n,?_⟩
  exact fun v win => DegreePruning.simple_path_avoiding reg.aleph0_le
    (G.comap e).neighborSet n v win

end OrdinalRay

#print axioms DegreePruning.large_iff_escapes
#print axioms DegreePruning.wins_iff_layer
#print axioms DegreePruning.simple_path_avoiding
#print axioms OrdinalRay.missing_type_forces_adaptive_paths
#print axioms OrdinalRay.full_type_of_robust_simple_path_starts
