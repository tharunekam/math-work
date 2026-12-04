import W19EventModel

/-!
Transport an explicitly indexed owner trace to the list-based event
certificate without choosing fresh marks or fresh physical gap values.
The two supplied embeddings must enumerate exactly the two actual masks.
-/

namespace W19NestFirstIndexed

open W19ClockTraps W19EventModel W19GapTree

private def ofIndexedAux {N K k₀ k₁ : ℕ} {o : Owner} {w : List Event}
    (first : Event) (rest : List Event) (hlen : rest.length = N)
    (L : Fin (N+1) → Event) (g : Fin N → ℕ)
    (first_eq : first = L 0) (trace_eq : ownerTrace o w = first :: rest)
    (at_eq : ∀ j, traceAt first rest j = L (Fin.cast (congrArg (·+1) hlen) j))
    (gap_eq : ∀ a, traceGaps rest a = g (Fin.cast hlen a))
    (zero : (L 0).gap = 0) (bound : ∀ a, 1 ≤ g a ∧ g a ≤ K)
    (e₀ : Fin (k₀+1) ↪o Fin (N+1)) (e₁ : Fin (k₁+1) ↪o Fin (N+1))
    (r₀ : ∀ j, (∃ i, e₀ i = j) ↔ selected false (L j) = true)
    (r₁ : ∀ j, (∃ i, e₁ i = j) ↔ selected true (L j) = true)
    (x : Fin k₀ → ℕ) (y : Fin k₁ → ℕ)
    (x_eq : ∀ a, intervalMax g (e₀ a.castSucc) (e₀ a.succ) = x a)
    (y_eq : ∀ a, intervalMax g (e₁ a.castSucc) (e₁ a.succ) = y a) :
    OwnerCertificate K o w k₀ k₁ x y := by
  subst N
  have hg : traceGaps rest = g := funext gap_eq
  let m₀ : MarkedSubsequence first rest false k₀ := ⟨e₀, fun j => by rw [at_eq]; exact r₀ j⟩
  let m₁ : MarkedSubsequence first rest true k₁ := ⟨e₁, fun j => by rw [at_eq]; exact r₁ j⟩
  refine ⟨first, rest, trace_eq, first_eq ▸ zero, ?_, m₀, m₁, ?_, ?_⟩
  · simpa only [hg] using bound
  · intro a
    change intervalMax (traceGaps rest) (e₀ a.castSucc) (e₀ a.succ) = x a
    simpa only [hg] using x_eq a
  · intro a
    change intervalMax (traceGaps rest) (e₁ a.castSucc) (e₁ a.succ) = y a
    simpa only [hg] using y_eq a

/-- A certificate constructor for a common physical trace, presented as a
function on leaf indices. Gap a is exactly the gap on leaf a+1. -/
def ofIndexed {N K k₀ k₁ : ℕ} {o : Owner} {w : List Event}
    (L : Fin (N+1) → Event) (g : Fin N → ℕ)
    (trace_eq : ownerTrace o w = List.ofFn L)
    (zero : (L 0).gap = 0) (gap : ∀ a, (L a.succ).gap = g a)
    (bound : ∀ a, 1 ≤ g a ∧ g a ≤ K)
    (e₀ : Fin (k₀+1) ↪o Fin (N+1)) (e₁ : Fin (k₁+1) ↪o Fin (N+1))
    (r₀ : ∀ j, (∃ i, e₀ i = j) ↔ selected false (L j) = true)
    (r₁ : ∀ j, (∃ i, e₁ i = j) ↔ selected true (L j) = true)
    (x : Fin k₀ → ℕ) (y : Fin k₁ → ℕ)
    (x_eq : ∀ a, intervalMax g (e₀ a.castSucc) (e₀ a.succ) = x a)
    (y_eq : ∀ a, intervalMax g (e₁ a.castSucc) (e₁ a.succ) = y a) :
    OwnerCertificate K o w k₀ k₁ x y := by
  let rest := List.ofFn fun a : Fin N => L a.succ
  have hn : rest.length = N := List.length_ofFn
  have hl : List.ofFn L = L 0 :: rest := List.ofFn_succ
  apply ofIndexedAux (L 0) rest hn L g rfl (trace_eq.trans hl) _ _ zero bound e₀ e₁
    r₀ r₁ x y x_eq y_eq
  · intro j
    unfold traceAt
    change (L 0 :: rest)[j.val] = _
    simp only [← hl, List.getElem_ofFn]
    rfl
  · intro a
    unfold traceGaps
    change rest[a.val].gap = _
    simp only [rest, List.getElem_ofFn]
    apply gap

end W19NestFirstIndexed
