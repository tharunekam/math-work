import CycleBridge

namespace OMA.TspRecovery
open OMA.S_mo_515627

/-- Cost optimality after a predecessor has been emitted and the final vertex is fixed. -/
def PinnedOptimal (w : Nat → Nat → ℝ) (a b : Nat) (U t : List Nat) : Prop :=
  t.Perm U ∧ t.getLast? = some b ∧ ∀ s : List Nat,
    s.Perm U → s.getLast? = some b → pathCost w (a :: t) ≤ pathCost w (a :: s)

def PathOptimal (w : Nat → Nat → ℝ) (U t : List Nat) : Prop :=
  t.Perm U ∧ ∀ s : List Nat, s.Perm U → pathCost w t ≤ pathCost w s

private theorem last_cons_nonempty (a : Nat) {s : List Nat} (hs : s ≠ []) :
    (a::s).getLast? = s.getLast? := by
  cases s with
  | nil => contradiction
  | cons b s => rfl

/-- Replacing the un-emitted part by any optimum produces another optimum.
This is the inductive tie-handling step for successive independent oracle answers. -/
theorem extend_pinned {w : Nat → Nat → ℝ} {a b c : Nat} {U V s t : List Nat}
    (prior : PinnedOptimal w a b U (c :: s)) (hs : s ≠ []) (live : V.Perm s)
    (next : PinnedOptimal w c b V t) : PinnedOptimal w a b U (c :: t) := by
  have same : t.Perm s := next.1.trans live
  have ht : t ≠ [] := fun h => hs (List.Perm.nil_eq (h ▸ same)).symm
  have last : s.getLast? = some b := (last_cons_nonempty c hs).symm.trans prior.2.1
  refine ⟨(same.cons c).trans prior.1, (last_cons_nonempty c ht).trans next.2.1, ?_⟩
  intro q hq lastq
  apply le_trans _ (prior.2.2 q hq lastq)
  change w a c + pathCost w (c :: t) ≤ w a c + pathCost w (c :: s)
  exact add_le_add (le_refl (w a c)) (next.2.2 s live.symm last)

/-- The first unrestricted oracle call supplies both endpoints; the remaining calls
may return any tied optimum with that terminal vertex. -/
theorem extend_first {w : Nat → Nat → ℝ} {a b : Nat} {U V s t : List Nat}
    (prior : PathOptimal w U (a :: s)) (last : s.getLast? = some b) (live : V.Perm s)
    (next : PinnedOptimal w a b V t) : PathOptimal w U (a :: t) := by
  refine ⟨((next.1.trans live).cons a).trans prior.1, ?_⟩
  intro q hq
  exact (next.2.2 s live.symm last).trans (prior.2 q hq)

theorem last_pinned (w : Nat → Nat → ℝ) (a b : Nat) :
    PinnedOptimal w a b [b] [b] := by
  refine ⟨.refl _, rfl, ?_⟩
  intro s hs _
  have eq : s = [b] := List.perm_singleton.mp hs
  subst s
  exact le_rfl

private theorem cost_cons_head (w : Nat → Nat → ℝ) (a x : Nat) (s : List Nat)
    (h : s.head? = some x) : pathCost w (a :: s) = w a x + pathCost w s := by
  cases s with
  | nil => simp at h
  | cons y ys =>
    have eq : y = x := Option.some.inj h
    subst y
    rfl

/-- An arbitrary optimal route returned for the pinned query can be oriented
toward b, yielding the exact minimum incoming-edge objective used in the loop. -/
theorem pinned_answer (hp : endpointStep) {U : List Nat} (hu : U.Nodup)
    (w : Nat → Nat → ℝ) (symm : ∀ i j, w i j = w j i) (a b : Nat) (W : ℝ)
    (hw : 0 ≤ W) (bound : ∀ x y, |w x y| ≤ W)
    (q₀ : Route Nat) (q₀perm : q₀.vertices.Perm U) (q₀end : q₀.endsAt b)
    (r : Route Nat)
    (best : minimumOn U (fun q => q.cost (shifted w (pin w a b
      ((6 * (U.length : ℝ) + 1) * (W + 1))))) r) :
    let oriented := if r.start = b then r.vertices.reverse else r.vertices
    PinnedOptimal w a b U oriented := by
  obtain ⟨ends, cmp⟩ := hp U w a b W hu hw bound q₀ q₀perm q₀end r best
  obtain ⟨rh,rl⟩ := route_ends r
  let oriented := if r.start = b then r.vertices.reverse else r.vertices
  have form : oriented.Perm U ∧ oriented.getLast? = some b ∧
      completion w a r = pathCost w (a :: oriented) + w a b := by
    by_cases hb : r.start = b
    · simp only [oriented,if_pos hb]
      refine ⟨r.vertices.reverse_perm.trans best.1, ?_, ?_⟩
      · simpa [List.getLast?_reverse,hb] using rh
      · rw [cost_cons_head w a r.finish _ (by simpa [List.head?_reverse] using rl),
            pathCost_reverse w symm, pathCost_vertices]
        unfold completion
        rw [hb]
        rw [add_comm (r.cost w + w a b) (w a r.finish), ← add_assoc]
    · have hf : r.finish = b := ends.resolve_left hb
      simp only [oriented,if_neg hb]
      refine ⟨best.1, by simpa [hf] using rl, ?_⟩
      rw [cost_cons_head w a r.start _ rh,pathCost_vertices]
      unfold completion
      rw [hf]
      rw [add_comm (r.cost w) (w a r.start)]
  refine ⟨form.1,form.2.1,?_⟩
  intro s hs last
  have len : 2 ≤ s.length := by
    have e := hs.trans best.1.symm
    have eq := e.length_eq
    simp [Route.vertices] at eq
    omega
  obtain ⟨q,hq⟩ := route_of_list s len
  have qperm : q.vertices.Perm U := hq.symm ▸ hs
  obtain ⟨qh,ql⟩ := route_ends q
  rw [hq] at qh ql
  have qe : q.finish = b := Option.some.inj (ql.symm.trans last)
  have hle := cmp q qperm (Or.inr qe)
  have cost : completion w a q = pathCost w (a :: s) + w a b := by
    rw [cost_cons_head w a q.start _ qh, ← hq,pathCost_vertices]
    unfold completion
    rw [qe]
    rw [add_comm (q.cost w) (w a q.start)]
  rw [form.2.2,cost] at hle
  exact le_of_add_le_add_right hle

end OMA.TspRecovery
