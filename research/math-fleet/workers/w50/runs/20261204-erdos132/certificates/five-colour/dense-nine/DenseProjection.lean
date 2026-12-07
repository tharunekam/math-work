module
prelude
public import Init.Data.List.Lemmas
public import Init.Data.List.Pairwise
public import Init.Data.Bool
public import Init.Data.Prod
public import Init.RCases
public import Init.ByCases
public section

namespace Erdos132.DenseProjection

/-- Position within the palette of colours already seen, or its length if new. -/
@[expose] def index {α : Type} [DecidableEq α] (a : α) : List α → Nat
  | [] => 0
  | b::rest => if a=b then 0 else 1+index a rest

/-- The restricted-growth digits used by the finite three- and four-colour orbits. -/
@[expose] def names {α : Type} [DecidableEq α] (seen : List α) : List α → List Nat
  | [] => []
  | a::rest =>
    let j := index a seen
    j :: names (if j=seen.length then seen++[a] else seen) rest

@[expose] def encoded {α : Type} [DecidableEq α] (word : List α) : Nat :=
  (names [] word).foldl (fun acc digit => 4*acc+digit) 0

theorem index_map {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β)
    (inj : ∀ {a b}, f a=f b → a=b) (v : α) (xs : List α) :
    index (f v) (xs.map f)=index v xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases eq : v=x
    · subst x
      simp [index]
    · have ne : f v≠f x := fun h => eq (inj h)
      simp [index,ne,eq,ih]

theorem names_map {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β)
    (inj : ∀ {a b}, f a=f b → a=b) (seen xs : List α) :
    names (seen.map f) (xs.map f) = names seen xs := by
  induction xs generalizing seen with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,names,index_map f inj,List.length_map]
    by_cases fresh : index a seen=seen.length
    · simp only [if_pos fresh]
      have tailEq := ih (seen++[a])
      simpa only [List.map_append,List.map_cons,List.map_nil] using congrArg (List.cons (index a seen)) tailEq
    · simp only [if_neg fresh]
      exact congrArg (List.cons (index a seen)) (ih seen)

theorem encoded_map {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β)
    (inj : ∀ {a b}, f a=f b → a=b) (word : List α) :
    encoded (word.map f)=encoded word := by
  unfold encoded
  rw [show names [] (word.map f)=names [] word from names_map f inj [] word]

theorem projected {ι α β : Type} [DecidableEq α] [DecidableEq β]
    (edges : List ι) (source : ι → α) (dest : ι → β) (f : α → β)
    (inj : ∀ {a b}, f a=f b → a=b) (agree : ∀ e, e∈edges → dest e=f (source e)) :
    encoded (edges.map dest) = encoded (edges.map source) := by
  have wrap : edges.map dest = (edges.map source).map f := by
    rw [List.map_map]
    apply List.map_congr_left
    intro e he
    exact agree e he
  rw [wrap,encoded_map f inj]

/-- Enumerate ordered samples without replacement. Only 720 terminal six-site charts occur. -/
@[expose] noncomputable def charts {α : Type} [DecidableEq α] : Nat → List α → List (List α)
  | 0, _ => [[]]
  | n+1, pool =>
    pool.flatMap fun a =>
      (charts n (pool.filter fun b => decide (b ≠ a))).map (List.cons a)

theorem charts_complete {α : Type} [DecidableEq α] (xs pool : List α)
    (unique : xs.Nodup) (avail : ∀ a ∈ xs, a ∈ pool) :
    xs ∈ charts xs.length pool := by
  induction xs generalizing pool with
  | nil => simp [charts]
  | cons x xs ih =>
    obtain ⟨apart, tail⟩ := List.nodup_cons.mp unique
    apply List.mem_flatMap.mpr
    refine ⟨x, avail x (by simp), List.mem_map.mpr ⟨xs, ?_, rfl⟩⟩
    apply ih _ tail
    intro y hy
    have ne : y ≠ x := by
      intro hx
      exact apart (hx ▸ hy)
    exact List.mem_filter.mpr ⟨avail y (by simp [hy]), by simp [ne]⟩

/-- A finite oracle checked on all charts applies to any injective sample. -/
theorem oracle_of_all {α : Type} [DecidableEq α] (test : List α → Bool)
    (pool xs : List α) (n : Nat) (len : xs.length=n)
    (unique : xs.Nodup) (avail : ∀ a ∈ xs, a ∈ pool)
    (checked : (charts n pool).all test = true) :
    test xs = true := by
  apply List.all_eq_true.mp checked xs
  rw [←len]
  exact charts_complete xs pool unique avail

end Erdos132.DenseProjection
#print axioms Erdos132.DenseProjection.projected
#print axioms Erdos132.DenseProjection.charts_complete
#print axioms Erdos132.DenseProjection.oracle_of_all
