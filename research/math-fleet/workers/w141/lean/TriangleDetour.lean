import OMAReductions.R_Erdos64_erdos_64_R4
import Mathlib.Data.List.Chain

namespace Erdos64C8

open SimpleGraph

/-- Consecutive triangles, recorded by their traversed endpoints and optional
third vertices. The list records the path that takes every detour. -/
inductive TrianglePath {V : Type*} (R : V → V → Prop) : ℕ → V → V → List V → Prop
  | nil (v : V) : TrianglePath R 0 v v [v]
  | step {n : ℕ} {u via v w : V} {full : List V}
      (rest : TrianglePath R n v w full) (direct : R u v)
      (leftEdge : R u via) (rightEdge : R via v) :
      TrianglePath R (n + 1) u w (u :: via :: full)

/-- Taking precisely k detours produces a path with n+k edges and unchanged ends.
The sublist certificate transfers distinctness from the fully expanded path. -/
theorem TrianglePath.route {V : Type*} {R : V → V → Prop}
    {n : ℕ} {u w : V} {full : List V} (h : TrianglePath R n u w full)
    (k : ℕ) (hk : k ≤ n) :
    ∃ tail : List V, (u :: tail).Sublist full ∧ (u :: tail).IsChain R ∧
      (u :: tail).getLast? = some w ∧ tail.length = n + k := by
  induction h generalizing k with
  | nil v =>
    have : k = 0 := by omega
    subst k
    exact ⟨[], List.Sublist.refl _, .singleton _, rfl, rfl⟩
  | @step n u via v w full rest direct leftEdge rightEdge ih =>
    cases k with
    | zero =>
      obtain ⟨tail, sub, chain, last, len⟩ := ih 0 (Nat.zero_le _)
      refine ⟨v :: tail, .cons_cons u (.cons via sub), chain.cons_cons direct, ?_, ?_⟩
      · simpa only [List.getLast?_cons_cons] using last
      · simp only [List.length_cons]; omega
    | succ k =>
      obtain ⟨tail, sub, chain, last, len⟩ := ih k (by omega)
      refine ⟨via :: v :: tail, .cons_cons u (.cons_cons via sub),
        (chain.cons_cons rightEdge).cons_cons leftEdge, ?_, ?_⟩
      · simpa only [List.getLast?_cons_cons] using last
      · simp only [List.length_cons]; omega

/-- An edge from the finish to the start closes every allowed route into
an actual copy of the corresponding cycle graph. -/
theorem TrianglePath.closed_cycles {V : Type*} {G : SimpleGraph V}
    {n : ℕ} {u w : V} {full : List V} (h : TrianglePath G.Adj n u w full)
    (hs : full.Nodup) (close : G.Adj w u) (k : ℕ) (hk : k ≤ n)
    (large : 3 ≤ n + k + 1) : SimpleGraph.cycleGraph (n + k + 1) ⊑ G := by
  obtain ⟨tail, sub, chain, last, len⟩ := h.route k hk
  have size : (u :: tail).length = n + k + 1 := by simp [len]
  have finish : (u :: tail).getLast (by simp) = w := by
    simpa only [List.getLast?_eq_some_getLast (List.cons_ne_nil u tail),
      Option.some.injEq] using last
  have ring := OMA.R_Erdos64_erdos_64_R4.cycle_of_ring G (u :: tail)
    (by simpa only [size] using large) (sub.nodup hs) chain
    (fun _ => by simpa only [finish, List.head_cons] using close)
  rwa [size] at ring

/-- In a graph without four- and eight-cycles an expanded path across two
through seven triangles cannot be closed by an edge between its endpoints. -/
theorem TrianglePath.no_short_closure {V : Type*} {G : SimpleGraph V}
    {n : ℕ} {u w : V} {full : List V} (h : TrianglePath G.Adj n u w full)
    (hs : full.Nodup) (low : 2 ≤ n) (high : n ≤ 7)
    (noFour : ¬ cycleGraph 4 ⊑ G) (noEight : ¬ cycleGraph 8 ⊑ G) : ¬ G.Adj w u := by
  intro edge
  by_cases small : n ≤ 3
  · have size : n + (3 - n) + 1 = 4 := by omega
    have ring := h.closed_cycles hs edge (3 - n) (by omega) (by omega)
    exact noFour (size ▸ ring)
  · have size : n + (7 - n) + 1 = 8 := by omega
    have ring := h.closed_cycles hs edge (7 - n) (by omega) (by omega)
    exact noEight (size ▸ ring)

/-- Two disjoint triangle paths joined at both ends produce cycles with
independently selected detours on the two sides. -/
theorem TrianglePath.two_routes {V : Type*} {G : SimpleGraph V}
    {n m : ℕ} {u v a b : V} {full₁ full₂ : List V}
    (p : TrianglePath G.Adj n u v full₁) (q : TrianglePath G.Adj m a b full₂)
    (distinct : (full₁ ++ full₂).Nodup) (bridge : G.Adj v a) (close : G.Adj b u)
    (i j : ℕ) (hi : i ≤ n) (hj : j ≤ m) (large : 3 ≤ n + i + (m + j) + 2) :
    cycleGraph (n + i + (m + j) + 2) ⊑ G := by
  obtain ⟨xs, sx, cx, lx, nx⟩ := p.route i hi
  obtain ⟨ys, sy, cy, ly, ny⟩ := q.route j hj
  obtain ⟨dx, dy, apart⟩ := List.nodup_append.mp distinct
  have simple : ((u :: xs) ++ (a :: ys)).Nodup := by
    exact List.nodup_append.mpr ⟨sx.nodup dx, sy.nodup dy,
      fun x hx y hy => apart x (sx.subset hx) y (sy.subset hy)⟩
  have path : ((u :: xs) ++ (a :: ys)).IsChain G.Adj := by
    apply cx.append cy
    simpa [lx] using bridge
  have size : ((u :: xs) ++ (a :: ys)).length = n + i + (m + j) + 2 := by
    simp only [List.length_append, List.length_cons]
    omega
  have last : (a :: ys).getLast (by simp) = b := by
    simpa only [List.getLast?_eq_some_getLast (List.cons_ne_nil a ys),
      Option.some.injEq] using ly
  have ring := OMA.R_Erdos64_erdos_64_R4.cycle_of_ring G ((u :: xs) ++ (a :: ys))
    (by simpa only [size] using large) simple path (fun hn => by
      rw [List.getLast_append_of_ne_nil hn (List.cons_ne_nil a ys), last]
      exact close)
  rwa [size] at ring

/-- If the two disjoint paths together cross between three and six triangles,
detours can be allocated between them to obtain eight vertices exactly. -/
theorem TrianglePath.eight_of_two_routes {V : Type*} {G : SimpleGraph V}
    {n m : ℕ} {u v a b : V} {full₁ full₂ : List V}
    (p : TrianglePath G.Adj n u v full₁) (q : TrianglePath G.Adj m a b full₂)
    (distinct : (full₁ ++ full₂).Nodup) (bridge : G.Adj v a) (close : G.Adj b u)
    (low : 3 ≤ n + m) (high : n + m ≤ 6) : cycleGraph 8 ⊑ G := by
  let i := min n (6 - (n + m))
  let j := 6 - (n + m) - i
  have hi : i ≤ n := Nat.min_le_left _ _
  have hj : j ≤ m := by unfold j i; omega
  have size : n + i + (m + j) + 2 = 8 := by unfold j i; omega
  have ring := p.two_routes q distinct bridge close i j hi hj (by omega)
  exact size ▸ ring

/-- When both outside edges have the same endpoint, regard that vertex as
a second path crossing zero triangles. This also covers distance one. -/
theorem TrianglePath.no_short_fan {V : Type*} {G : SimpleGraph V}
    {n : ℕ} {a b v : V} {full : List V} (p : TrianglePath G.Adj n a b full)
    (distinct : (full ++ [v]).Nodup) (fromEnd : G.Adj b v) (toStart : G.Adj v a)
    (low : 2 ≤ n) (high : n ≤ 6) (noFour : ¬ cycleGraph 4 ⊑ G)
    (noEight : ¬ cycleGraph 8 ⊑ G) : False := by
  have q : TrianglePath G.Adj 0 v v [v] := .nil v
  by_cases h : n = 2
  · subst n
    exact noFour (p.two_routes q distinct fromEnd toStart 0 0 (by decide) (by decide) (by decide))
  · exact noEight (p.eight_of_two_routes q distinct fromEnd toStart (by omega) (by omega))

end Erdos64C8
