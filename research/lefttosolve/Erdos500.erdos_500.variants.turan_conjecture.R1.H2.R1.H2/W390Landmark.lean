import Mathlib.Tactic

/-! Uniform sampling with replacement for the two-stage link predictor. -/
namespace W390Landmark

variable {V : Type*}

def force (w : ℕ) : Option Bool :=
  if w = 2 then none else some (decide (w = 1))

/-- Three of four face values determine the last one unless their sum is two. -/
theorem force_correct {w : ℕ} (hw : w ≤ 3) (edge : Bool)
    (h1 : w + edge.toNat ≠ 1) (h4 : w + edge.toNat ≠ 4) {bit : Bool}
    (h : force w = some bit) : bit = edge := by
  cases edge <;> cases bit <;> interval_cases w <;> simp_all [force, Bool.toNat]

def firstForce (w : V → ℕ) : List V → Option Bool
  | [] => none
  | x :: xs => (force (w x)).orElse (fun _ => firstForce w xs)

theorem firstForce_none_iff (w : V → ℕ) (xs : List V) :
    firstForce w xs = none ↔ ∀ x ∈ xs, w x = 2 := by
  induction xs with
  | nil => simp [firstForce]
  | cons y ys ih =>
    by_cases h : w y = 2
    · simp [firstForce, force, h, ih]
    · simp [firstForce, force, h]

/-- A mistaken forced prediction points to a forbidden four-face total at an
actual sampled pivot. -/
theorem wrong_firstForce {w : V → ℕ} (xs : List V) (edge bit : Bool)
    (hw : ∀ x ∈ xs, w x ≤ 3) (h : firstForce w xs = some bit) (hne : bit ≠ edge) :
    ∃ x ∈ xs, w x + edge.toNat = 1 ∨ w x + edge.toNat = 4 := by
  induction xs with
  | nil => simp [firstForce] at h
  | cons y ys ih =>
    cases hy : force (w y) with
    | none =>
      have hr : firstForce w ys = some bit := by simpa [firstForce, hy] using h
      obtain ⟨x, hx, hb⟩ := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) hr
      exact ⟨x, List.mem_cons_of_mem _ hx, hb⟩
    | some b =>
      have hb : b = bit := by simpa [firstForce, hy] using h
      subst b
      refine ⟨y, List.mem_cons_self, ?_⟩
      by_contra! hc
      exact hne (force_correct (hw y List.mem_cons_self) edge hc.1 hc.2 hy)

section Fallback

variable [DecidableEq V] [Fintype V]

/-- Return the color of the first sampled point in either eligible class.
The empty sample and samples missing both classes use the fixed default. -/
def firstColor (zero one : Finset V) (dflt : Bool) :
    (l : ℕ) → (Fin l → V) → Bool
  | 0, _ => dflt
  | l+1, s => if s 0 ∈ zero then false else
      if s 0 ∈ one then true else firstColor zero one dflt l (Fin.tail s)

def loss (zero one : ℕ) (bit : Bool) : ℕ := if bit then zero else one

/-- Number of mismatched pairs (unresolved query, auxiliary sample). -/
def errorSum (zero one : Finset V) (dflt : Bool) (l : ℕ) : ℕ :=
  ∑ s : Fin l → V, loss zero.card one.card (firstColor zero one dflt l s)

private theorem three_sums (A B : Finset V) (hd : Disjoint A B) (a b c : ℕ) :
    (∑ x : V, if x ∈ A then a else if x ∈ B then b else c) =
      A.card * a + B.card * b + (Finset.univ \ (A ∪ B)).card * c := by
  classical
  have separate (x : V) :
      (if x ∈ A then a else if x ∈ B then b else c) =
        (if x ∈ A then a else 0) + (if x ∈ B then b else 0) +
          (if x ∈ Finset.univ \ (A ∪ B) then c else 0) := by
    by_cases ha : x ∈ A
    · have hb : x ∉ B := fun h => (Finset.disjoint_left.mp hd) ha h
      simp [ha, hb]
    · by_cases hb : x ∈ B <;> simp [ha, hb]
  have sumI (S : Finset V) (z : ℕ) : (∑ x : V, if x ∈ S then z else 0) = S.card * z := by
    rw [← Finset.sum_filter]
    simp
  simp_rw [separate, Finset.sum_add_distrib]
  rw [sumI, sumI, sumI]

theorem errorSum_succ (A B : Finset V) (hd : Disjoint A B) (dflt : Bool) (l : ℕ) :
    errorSum A B dflt (l+1) = 2 * A.card * B.card * (Fintype.card V)^l +
      (Finset.univ \ (A ∪ B)).card * errorSum A B dflt l := by
  classical
  let f (s : Fin (l + 1) → V) := loss A.card B.card (firstColor A B dflt (l + 1) s)
  have reindex : (∑ s, f s) = ∑ x : V, ∑ t : Fin l → V, f (Fin.cons x t) := by
    calc
      _ = ∑ p : V × (Fin l → V), f (Fin.cons p.1 p.2) :=
        (Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (l + 1) => V)) f).symm
      _ = _ := Fintype.sum_prod_type _
  have hinner (x : V) : (∑ t : Fin l → V, f (Fin.cons x t)) =
      if x ∈ A then (Fintype.card V)^l * B.card
      else if x ∈ B then (Fintype.card V)^l * A.card else errorSum A B dflt l := by
    by_cases ha : x ∈ A
    · simp [f, firstColor, ha, loss]
    · by_cases hb : x ∈ B
      · simp [f, firstColor, ha, hb, loss]
      · simp [f, firstColor, ha, hb, errorSum]
  change (∑ s, f s) = _
  rw [reindex]
  simp_rw [hinner]
  rw [three_sums A B hd]
  ring

private theorem two_min (a b : ℕ) : a * b ≤ min a b * (a + b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    nlinarith
  · rw [min_eq_right h]
    nlinarith

/-- Exact geometric miss bound before division by the number of samples.
The two classes are the unresolved zero and one extensions at a fixed pair. -/
theorem fallback_count (A B : Finset V) (hd : Disjoint A B) (dflt : Bool) (l : ℕ) :
    errorSum A B dflt l ≤ 2 * min A.card B.card * (Fintype.card V)^l +
      (A.card + B.card) * (Finset.univ \ (A ∪ B)).card^l := by
  let N := Fintype.card V
  let u := (Finset.univ \ (A ∪ B)).card
  have hN : N = A.card + B.card + u := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (A ∪ B))
    rw [Finset.card_union_of_disjoint hd, Finset.card_univ] at h
    change _ = _ + (Finset.univ \ (A ∪ B)).card
    omega
  change errorSum A B dflt l ≤ 2 * min A.card B.card * N^l + (A.card + B.card) * u^l
  induction l with
  | zero =>
    cases dflt <;> simp [errorSum, firstColor, loss] <;> omega
  | succ l ih =>
    rw [errorSum_succ A B hd]
    change 2 * A.card * B.card * N^l + u * errorSum A B dflt l ≤ _
    have hh := Nat.mul_le_mul_left u ih
    have hab := Nat.mul_le_mul_right (2 * N^l) (two_min A.card B.card)
    have hn := congrArg (fun t => 2 * min A.card B.card * N^l * t) hN
    simp only [pow_succ]
    nlinarith only [hh, hab, hn]

private theorem binomial_first (u d l : ℕ) :
    u^(l+1) + (l+1) * d * u^l ≤ (u+d)^(l+1) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h := Nat.mul_le_mul_right (u+d) ih
    simp only [pow_succ] at h ⊢
    nlinarith only [h, Nat.zero_le ((l + 1) * d * d * u^l)]

/-- A distribution-free error bound: after normalizing by |V|^(l+1), the
minority term is twice its vertex proportion and the miss term is 1/(l+1). -/
theorem fallback_count_uniform (A B : Finset V) (hd : Disjoint A B) (dflt : Bool) (l : ℕ) :
    (l+1) * errorSum A B dflt l ≤
      ((l+1) * 2 * min A.card B.card + Fintype.card V) * (Fintype.card V)^l := by
  let u := (Finset.univ \ (A ∪ B)).card
  have hn : u + (A.card + B.card) = Fintype.card V := by
    simpa only [u, ← Finset.card_union_of_disjoint hd, Finset.card_univ] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (A ∪ B))
  have hc := Nat.mul_le_mul_left (l+1) (fallback_count A B hd dflt l)
  have hb := binomial_first u (A.card + B.card) l
  rw [hn, pow_succ (Fintype.card V)] at hb
  change (l + 1) * errorSum A B dflt l ≤
    (l + 1) * (2 * min A.card B.card * (Fintype.card V)^l + (A.card + B.card) * u^l) at hc
  nlinarith only [hc, hb]

end Fallback

end W390Landmark
