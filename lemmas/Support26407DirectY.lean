import Repeated41TailEulerOvershoot

/-!
Euler exclusions for the six named ordinary primes on the 26407 Y arm.
The finite check uses the exact products of integer factors.
-/
namespace Support26407DirectY

open Repeated41TailEulerOvershoot

def base : List Nat := fixed ++ [26407, 131071, 262111, 524287, 524221, 671743, 4194271]

def names : List Nat := [10747903, 13520383, 13676287, 13770751, 16777183, 33554167]

def firstFour : List Nat := [10747903, 13520383, 13676287, 13770751]

private def selections : List Nat → List (List Nat)
  | [] => [[]]
  | p :: ps =>
    let rest := selections ps
    rest ++ rest.map (p :: ·)

private theorem filter_mem (f : Nat → Bool) (xs : List Nat) : xs.filter f ∈ selections xs := by
  induction xs with
  | nil => simp [selections]
  | cons x xs ih =>
    cases b : f x with
    | false =>
      simp only [List.filter_cons, b, Bool.false_eq_true, ↓reduceIte]
      exact List.mem_append_left _ ih
    | true =>
      simp only [List.filter_cons, b, ↓reduceIte]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_, ih, rfl⟩)

private theorem overshoot_table :
    (selections names).all (fun ys => decide
      ((base ++ ys).Nodup ∧ (4 < ys.length → 2 * (base ++ ys).prod < numerator (base ++ ys)))) = true := by
  decide +kernel

/-- At most four of the six named primes can occur in an ordinary support
satisfying the physical unitary balance on this arm. -/
theorem selected_le_four {u v : Nat} (hu : 0 < u) (hv : 0 < v) (V : List Nat)
    (pos : ∀ p ∈ V, 0 < p) (inc : base ⊆ V)
    (bal : (u + 1) * (v + 1) * numerator V = 2 * u * v * V.prod) :
    (names.filter (fun p => V.contains p)).length ≤ 4 := by
  let ys := names.filter (fun p => V.contains p)
  have row := of_decide_eq_true
    (List.all_eq_true.mp overshoot_table ys (filter_mem (fun p => V.contains p) names))
  apply Nat.le_of_not_lt
  intro many
  apply excess hu hv V (base ++ ys) pos row.1 _ (row.2 many) bal
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact inc h
  · exact List.contains_iff_mem.mp (List.mem_filter.mp h).2

/-- The four smallest named primes already exceed the Euler limit together. -/
theorem first_four_forbidden {u v : Nat} (hu : 0 < u) (hv : 0 < v) (V : List Nat)
    (pos : ∀ p ∈ V, 0 < p) (inc : base ⊆ V)
    (bal : (u + 1) * (v + 1) * numerator V = 2 * u * v * V.prod) :
    ¬ firstFour ⊆ V := by
  intro four
  apply excess hu hv V (base ++ firstFour) pos (by decide +kernel) _ (by decide +kernel) bal
  intro q h
  rcases List.mem_append.mp h with h | h
  · exact inc h
  · exact four h

theorem constraints {u v : Nat} (hu : 0 < u) (hv : 0 < v) (V : List Nat)
    (pos : ∀ p ∈ V, 0 < p) (inc : base ⊆ V)
    (bal : (u + 1) * (v + 1) * numerator V = 2 * u * v * V.prod) :
    (names.filter (fun p => V.contains p)).length ≤ 4 ∧ ¬ firstFour ⊆ V :=
  ⟨selected_le_four hu hv V pos inc bal, first_four_forbidden hu hv V pos inc bal⟩

#print axioms constraints
end Support26407DirectY
