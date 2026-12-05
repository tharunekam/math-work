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

end Erdos64C8
