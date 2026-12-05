import W69CNFDefs
import Mathlib.Data.Nat.Digits.Lemmas

/-! # Passing from canonical digit words to a single padded slice -/

namespace W69Padded

open W69CNF

/-- Canonical digits, most significant first, in the finite positional alphabet. -/
def canonical (b : ℕ) (hb : 2 ≤ b) (x : ℕ) : List (Fin b) :=
  (Nat.digits b x).reverse.map (fun d => ⟨d % b, Nat.mod_lt _ (by omega)⟩)

private theorem canonical_vals (b : ℕ) (hb : 2 ≤ b) (x : ℕ) :
    (canonical b hb x).map Fin.val = (Nat.digits b x).reverse := by
  have go (l : List ℕ) (h : ∀ d ∈ l, d < b) :
      (l.map (fun d => (⟨d % b, Nat.mod_lt _ (by omega)⟩ : Fin b))).map Fin.val = l := by
    induction l with
    | nil => rfl
    | cons d l ih =>
      exact congrArg₂ List.cons (Nat.mod_eq_of_lt (h d (by simp)))
        (ih (fun e he => h e (List.mem_cons_of_mem _ he)))
  exact go _ (fun _ hd => Nat.digits_lt_base (by omega) (by simpa using hd))

theorem canonical_length (b : ℕ) (hb : 2 ≤ b) (x : ℕ) :
    (canonical b hb x).length = (Nat.digits b x).length := by simp [canonical]

private theorem value_digits {b : ℕ} (w : List (Fin b)) :
    value w = Nat.ofDigits b (w.map Fin.val).reverse := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    simp only [value, List.map_cons, Nat.ofDigits_reverse_cons, List.length_map, ih]
    ring

theorem canonical_value (b : ℕ) (hb : 2 ≤ b) (x : ℕ) :
    value (canonical b hb x) = x := by
  rw [value_digits, canonical_vals, List.reverse_reverse, Nat.ofDigits_digits]

private theorem value_pad {b : ℕ} (z : Fin b) (hz : z.val = 0) (k : ℕ) (w : List (Fin b)) :
    value (List.replicate k z ++ w) = value w := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, value, hz, ih]

private abbrev Label (V : Type*) := V ⊕ Bool
private def old {V : Type*} (v : V) : Label V := Sum.inl v
private def start (V : Type*) : Label V := Sum.inr true
private def zero (V : Type*) : Label V := Sum.inr false

private def meaning {V : Type*} {b : ℕ} (G : Grammar V b) (z : Fin b) :
    Label V → List (Fin b) → Prop
  | .inl v, w => Generates G v w
  | .inr false, w => w = [z]
  | .inr true, w => ∃ k u, w = List.replicate k z ++ u ∧ Generates G G.start u

/-- Padding adds a start symbol and a literal-zero symbol, preserving finiteness. -/
private def padded {V : Type*} {b : ℕ} (G : Grammar V b) (z : Fin b) : Grammar (Label V) b where
  start := start V
  terminal v d := meaning G z v [d]
  binary v l r := ∀ u w, meaning G z l u → meaning G z r w → meaning G z v (u ++ w)

private theorem sound {V : Type*} {b : ℕ} {G : Grammar V b} {z : Fin b} {v w}
    (h : Generates (padded G z) v w) : meaning G z v w := by
  induction h with
  | digit h => exact h
  | join h _ _ il ir => exact h _ _ il ir

private theorem embed {V : Type*} {b : ℕ} {G : Grammar V b} (z : Fin b) {v w}
    (h : Generates G v w) : Generates (padded G z) (old v) w := by
  induction h with
  | digit h => exact .digit (.digit h : Generates G _ _)
  | join h _ _ il ir =>
    refine Generates.join ?_ il ir
    intro _ _ hu hw
    exact Generates.join h hu hw

private theorem liftMeaning {V : Type*} {b : ℕ} {G : Grammar V b} {z : Fin b} {v t w}
    (h : Generates (padded G z) v w)
    (inc : ∀ s, meaning G z v s → meaning G z t s) :
    Generates (padded G z) t w := by
  cases h with
  | digit hd => exact .digit (inc _ hd)
  | join hb hl hr =>
    refine Generates.join ?_ hl hr
    intro u v hu hv
    exact inc _ (hb u v hu hv)

private theorem pad {V : Type*} {b : ℕ} {G : Grammar V b} (z : Fin b) {w}
    (h : Generates G G.start w) (k : ℕ) :
    Generates (padded G z) (start V) (List.replicate k z ++ w) := by
  induction k with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    apply liftMeaning (embed z h)
    intro s hs
    exact ⟨0,s,rfl,hs⟩
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    exact Generates.join (G := padded G z) (l := zero V) (r := start V)
      (u := [z]) (w := List.replicate k z ++ w)
      (fun u v hu hv => by
        obtain ⟨i,t,rfl,ht⟩ := hv
        change u = [z] at hu
        subst u
        exact ⟨i+1,t,by simp [List.replicate_succ],ht⟩)
      (Generates.digit (rfl : [z] = [z])) ih

/-- A grammar recognizing the positive canonical words gives a finite CNF
grammar whose length-n numerical values are exactly all positive marks below b^n. -/
theorem exists_padded {V : Type*} {b : ℕ} (hb : 2 ≤ b)
    (G : Grammar V b) (A : Set ℕ)
    (recognizes : ∀ w, Generates G G.start w ↔ ∃ x ∈ A, 0 < x ∧ w = canonical b hb x) :
    ∃ P : Grammar (V ⊕ Bool) b, ∀ n, values P n = A ∩ Set.Icc 1 (b^n-1) := by
  let z : Fin b := ⟨0,by omega⟩
  refine ⟨padded G z, fun n => ?_⟩
  ext x
  constructor
  · rintro ⟨w, hw, hlen, rfl⟩
    obtain ⟨k,u,rfl,hu⟩ := sound hw
    obtain ⟨x,hA,hx,rfl⟩ := (recognizes _).mp hu
    rw [value_pad z rfl, canonical_value]
    simp only [List.length_append, List.length_replicate, canonical_length] at hlen
    have hlt := (Nat.digits_length_le_iff (b := b) (k := n) (by omega) x).mp (by omega)
    exact ⟨hA,hx,by omega⟩
  · rintro ⟨hA,hx,hxn⟩
    have hpos : 0 < b^n := pow_pos (by omega) _
    have hlt : x < b^n := by omega
    let u := canonical b hb x
    have hl : u.length ≤ n := by
      rw [show u = canonical b hb x by rfl, canonical_length]
      exact (Nat.digits_length_le_iff (by omega) _).mpr hlt
    let k := n-u.length
    refine ⟨List.replicate k z ++ u, pad z ((recognizes _).mpr ⟨x,hA,hx,rfl⟩) k, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate]
      dsimp [k]
      omega
    · rw [value_pad z rfl]
      exact canonical_value _ _ _

end W69Padded
