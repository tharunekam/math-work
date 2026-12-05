prelude
import Init.Omega

namespace GridCubicPropagation

def Three (P : Nat → Prop) (i : Nat) : Prop :=
  P i ∧ P (i + 1) ∧ P (i + 2)

/-- The three uses of the eight-of-nine implication needed by propagation. -/
structure WindowRule (m : Nat) (A B D : Nat → Prop) : Prop where
  nextA (i j : Nat) (hi : i + 2 < m) (hj : j + 2 < m) :
    A i → A (i + 1) → Three B j → Three D (i + j + 1) → A (i + 2)
  nextB (i j : Nat) (hi : i + 2 < m) (hj : j + 2 < m) :
    Three A i → B j → B (j + 1) → Three D (i + j + 1) → B (j + 2)
  nextD (i j : Nat) (hi : i + 2 < m) (hj : j + 2 < m) :
    Three A i → Three B j → D (i + j + 1) → D (i + j + 2) → D (i + j + 3)

structure Prefix (A B D : Nat → Prop) (p : Nat) : Prop where
  first (n : Nat) : n ≤ p → A n
  second (n : Nat) : n ≤ p → B n
  diagonal (n : Nat) : 1 ≤ n → n < 2 * p → D n

private theorem tripleOfPrefix {P : Nat → Prop} {p i : Nat}
    (h : ∀ n, n ≤ p → P n) (hi : i + 2 ≤ p) : Three P i :=
  ⟨h _ (by omega), h _ (by omega), h _ hi⟩

private theorem tripleOfInterval {P : Nat → Prop} {p i : Nat}
    (h : ∀ n, 1 ≤ n → n < 2 * p → P n) (lo : 1 ≤ i) (hi : i + 2 < 2 * p) : Three P i :=
  ⟨h _ lo (by omega), h _ (by omega) (by omega), h _ (by omega) hi⟩

private theorem extendPrefix {P : Nat → Prop} {p : Nat}
    (before : ∀ n, n ≤ p → P n) (last : P (p + 1)) (n : Nat) (hn : n ≤ p + 1) : P n := by
  by_cases h : n ≤ p
  · exact before n h
  · have e : n = p + 1 := by omega
    exact e.symm ▸ last

theorem grow {m p : Nat} {A B D : Nat → Prop} (w : WindowRule m A B D)
    (hp : 3 ≤ p) (room : p + 1 < m) (old : Prefix A B D p) : Prefix A B D (p + 1) := by
  have a := w.nextA (p-1) 0 (by omega) (by omega)
    (old.first _ (by omega)) (old.first _ (by omega))
    (tripleOfPrefix old.second (by omega)) (tripleOfInterval old.diagonal (by omega) (by omega))
  have b := w.nextB 0 (p-1) (by omega) (by omega)
    (tripleOfPrefix old.first (by omega)) (old.second _ (by omega)) (old.second _ (by omega))
    (tripleOfInterval old.diagonal (by omega) (by omega))
  rw [show p-1+2 = p+1 by omega] at a b
  have first := extendPrefix old.first a
  have second := extendPrefix old.second b
  have d0 := w.nextD (p-1) (p-2) (by omega) (by omega)
    (tripleOfPrefix first (by omega)) (tripleOfPrefix second (by omega))
    (old.diagonal _ (by omega) (by omega)) (old.diagonal _ (by omega) (by omega))
  rw [show p-1+(p-2)+3 = 2*p by omega] at d0
  have dpre : D (p-1+(p-1)+2) := (show p-1+(p-1)+2 = 2*p by omega).symm ▸ d0
  have d1 := w.nextD (p-1) (p-1) (by omega) (by omega)
    (tripleOfPrefix first (by omega)) (tripleOfPrefix second (by omega))
    (old.diagonal _ (by omega) (by omega)) dpre
  rw [show p-1+(p-1)+3 = 2*p+1 by omega] at d1
  refine ⟨first,second,?_⟩
  intro n hn ht
  by_cases lt : n < 2*p
  · exact old.diagonal n hn lt
  · by_cases eq0 : n = 2*p
    · exact eq0.symm ▸ d0
    · exact (show n = 2*p+1 by omega).symm ▸ d1

/-- Nine seed marks force all two axial families and every interior diagonal. -/
theorem nine_mark_propagation {m : Nat} {A B D : Nat → Prop}
    (w : WindowRule m A B D) (hm : 4 ≤ m) (a : Three A 0) (b : Three B 0)
    (d1 : D 1) (d2 : D 2) (d4 : D 4) : Prefix A B D (m-1) := by
  have d3 : D 3 := w.nextD 0 0 (by omega) (by omega) a b d1 d2
  have a3 : A 3 := w.nextA 1 0 (by omega) (by omega) a.2.1 a.2.2 b ⟨d2,d3,d4⟩
  have b3 : B 3 := w.nextB 0 1 (by omega) (by omega) a b.2.1 b.2.2 ⟨d2,d3,d4⟩
  have d5 : D 5 := w.nextD 1 1 (by omega) (by omega) ⟨a.2.1,a.2.2,a3⟩
    ⟨b.2.1,b.2.2,b3⟩ d3 d4
  have seed : Prefix A B D 3 := by
    constructor
    · intro n hn
      have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases h with e | e | e | e
      · exact e.symm ▸ a.1
      · exact e.symm ▸ a.2.1
      · exact e.symm ▸ a.2.2
      · exact e.symm ▸ a3
    · intro n hn
      have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases h with e | e | e | e
      · exact e.symm ▸ b.1
      · exact e.symm ▸ b.2.1
      · exact e.symm ▸ b.2.2
      · exact e.symm ▸ b3
    · intro n lo hi
      have h : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
      rcases h with e | e | e | e | e
      · exact e.symm ▸ d1
      · exact e.symm ▸ d2
      · exact e.symm ▸ d3
      · exact e.symm ▸ d4
      · exact e.symm ▸ d5
  have allPrefixes (k : Nat) : 3+k < m → Prefix A B D (3+k) := by
    induction k with
    | zero => intro _; exact seed
    | succ k ih =>
      intro hk
      exact grow (p := 3+k) w (by omega) hk (ih (by omega))
  have last := allPrefixes (m-4) (by omega)
  rw [show 3+(m-4) = m-1 by omega] at last
  exact last

end GridCubicPropagation

#print axioms GridCubicPropagation.grow
#print axioms GridCubicPropagation.nine_mark_propagation
