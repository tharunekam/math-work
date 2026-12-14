import RouterFinal
import FaceLayer8Part00

/-!
UNCOMPILED LOCAL PROTOTYPE, source411, session sess-20261214-0602-3kmy.
The closed sample is the first four rows of the first 186-row top branch.
The final conditional assembly helper explicitly retains the four other children.
No original HeavyMesh source, assignment order or endpoint is changed.
-/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

namespace E128FiniteLinksPrototype3kmy
open W160ConcreteFan W160RouterFinal W160MeshNodes

theorem links_cons_of_members {U K : Type*} [DecidableEq U] {n : ℕ}
    (archived : K → Fin n → U) {vs : List U} {rows : List (List U)}
    {k : K} {ks : List K}
    (head : ∀ u ∈ vs, u ∈ List.ofFn (archived k))
    (tail : links archived rows ks = true) :
    links archived (vs :: rows) (k :: ks) = true := by
  simpa [links] using And.intro head tail

theorem links_append {U K : Type*} [DecidableEq U] {n : ℕ}
    (archived : K → Fin n → U)
    {xs ys : List (List U)} {ks ls : List K}
    (hxs : links archived xs ks = true) (hys : links archived ys ls = true) :
    links archived (xs ++ ys) (ks ++ ls) = true := by
  induction xs generalizing ks with
  | nil =>
    cases ks with
    | nil => exact hys
    | cons _ _ => cases hxs
  | cons vs xs ih =>
    cases ks with
    | nil => cases hxs
    | cons k ks =>
      have hparts :
          vs.all (fun u => decide (u ∈ List.ofFn (archived k))) = true ∧
            links archived xs ks = true :=
        Bool.and_eq_true_iff.mp hxs
      exact Bool.and_eq_true_iff.mpr ⟨hparts.1, ih (ks := ks) hparts.2⟩

/-- Add one shared fan apex without re-deciding child membership predicates. -/
theorem links_map_cons {U K : Type*} [DecidableEq U] {n : ℕ}
    (archived : K → Fin n → U) (apex : U)
    {rows : List (List U)} {ks : List K}
    (h : links archived rows ks = true)
    (ha : ∀ k ∈ ks, apex ∈ List.ofFn (archived k)) :
    links archived (rows.map (fun vs => apex :: vs)) ks = true := by
  induction rows generalizing ks with
  | nil =>
    cases ks with
    | nil => rfl
    | cons k ks => simp [links] at h
  | cons vs rows ih =>
    cases ks with
    | nil => simp [links] at h
    | cons k ks =>
      have hh :
          (∀ u ∈ vs, u ∈ List.ofFn (archived k)) ∧
            links archived rows ks = true := by
        simpa [links] using h
      apply links_cons_of_members archived
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ha k (by simp)
        · exact hh.1 u hu
      · exact ih (ks := ks) hh.2 (fun j hj => ha j (List.mem_cons_of_mem k hj))

/-- Explicit columns certify membership with no search over the archived array. -/
theorem members_of_columns {U K : Type*} {n m : ℕ}
    (archived : K → Fin n → U) (k : K)
    (row : Fin m → U) (columns : Fin m → Fin n)
    (hcolumns : ∀ i, archived k (columns i) = row i) :
    ∀ u ∈ List.ofFn row, u ∈ List.ofFn (archived k) := by
  intro u hu
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp hu
  exact List.mem_ofFn.mpr ⟨columns i, (hcolumns i).trans hi⟩

/-- One opaque equality: archive lookup is outside all membership proofs. -/
private theorem archived436_eq :
    archived (436 : Fin 1006) = (![0, 5, 9, 29, 57, 58, 59, 68, 72, 73] : X → U) := by
  rfl

private def row000 : Fin 10 → U := ![29, 0, 68, 73, 5, 9, 57, 58, 59, 72]
private def columns000 : Fin 10 → X := ![3, 0, 7, 9, 1, 2, 4, 5, 6, 8]

private theorem row000_members :
    ∀ u ∈ List.ofFn row000, u ∈ List.ofFn (archived (436 : Fin 1006)) := by
  apply members_of_columns archived (436 : Fin 1006) row000 columns000
  intro i
  rw [archived436_eq]
  fin_cases i <;> rfl

end E128FiniteLinksPrototype3kmy
