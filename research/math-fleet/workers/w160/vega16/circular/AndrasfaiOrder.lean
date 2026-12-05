import Mathlib

/-! A coloring into an Andrásfai graph with an unused color descends one order.
For graphs on at most sixteen vertices, orders above five therefore add no
supports beyond those admitting an order-five coloring. -/
namespace W160CircleOrder

def size (d : Nat) : Nat := 3 * d - 1

/-- The usual cyclic ordering of the Andrásfai graph, expressed in either direction. -/
def Adj (d x y : Nat) : Prop :=
  (x + d ≤ y ∧ y ≤ x + (2 * d - 1)) ∨ (y + d ≤ x ∧ x ≤ y + (2 * d - 1))

/-- Shift the first color after the cut to zero. The cut may equal the period. -/
def shift (n cut x : Nat) : Nat := if cut ≤ x then x - cut else x + n - cut

private theorem shift_avoids_last {n c x : Nat} (hc : c < n) (hx : x < n) (hne : x ≠ c) :
    shift n (c + 1) x < n - 1 := by
  unfold shift
  split <;> omega

private theorem shift_adj {d cut x y : Nat} (hd : 1 ≤ d) (hc : cut ≤ size d)
    (hx : x < size d) (hy : y < size d) (h : Adj d x y) :
    Adj d (shift (size d) cut x) (shift (size d) cut y) := by
  unfold Adj at h ⊢
  unfold size at *
  unfold shift
  split_ifs <;> omega

/-- Two gaps are contracted after the missing final color is removed. -/
def compress (t x : Nat) : Nat :=
  if x ≤ t then x else if x ≤ 2*t + 2 then x - 1 else x - 2

private theorem compress_lt {t x : Nat} (hx : x < size (t+2) - 1) :
    compress t x < size (t+1) := by
  unfold size at hx ⊢
  unfold compress
  split_ifs <;> omega

private theorem compress_adj {t x y : Nat}
    (hx : x < size (t+2) - 1) (hy : y < size (t+2) - 1) (h : Adj (t+2) x y) :
    Adj (t+1) (compress t x) (compress t y) := by
  unfold Adj at h ⊢
  unfold size at hx hy
  unfold compress
  split_ifs <;> omega

/-- A map from the source relation to the indicated Andrásfai graph. -/
def MapsTo {V : Type*} (G : V → V → Prop) (d : Nat) : Prop :=
  ∃ f : V → Fin (size d), ∀ ⦃x y⦄, G x y → Adj d (f x).val (f y).val

theorem descend {V : Type*} [Fintype V] {G : V → V → Prop} {t : Nat}
    (small : Fintype.card V < size (t+2)) (h : MapsTo G (t+2)) : MapsTo G (t+1) := by
  classical
  obtain ⟨f, hf⟩ := h
  have missing : ¬ Function.Surjective f := by
    intro surj
    have bound := Fintype.card_le_of_surjective f surj
    rw [Fintype.card_fin] at bound
    omega
  obtain ⟨c, hc⟩ : ∃ c : Fin (size (t+2)), ∀ x, f x ≠ c := by
    by_contra! every
    exact missing every
  let z (x : V) := shift (size (t+2)) (c.val + 1) (f x).val
  have hz (x : V) : z x < size (t+2) - 1 :=
    shift_avoids_last c.isLt (f x).isLt (fun eq => hc x (Fin.ext eq))
  refine ⟨fun x => ⟨compress t (z x), compress_lt (hz x)⟩, ?_⟩
  intro x y hxy
  apply compress_adj (hz x) (hz y)
  exact shift_adj (by omega) (by have := c.isLt; omega) (f x).isLt (f y).isLt (hf hxy)

/-- Once the next order has more colors than the source has vertices, no
higher Andrásfai order enlarges the class of admissible source graphs. -/
theorem reduce_to_order {V : Type*} [Fintype V] {G : V → V → Prop}
    (m : Nat) (bound : Fintype.card V < size (m+2)) (k : Nat) :
    MapsTo G ((m+1)+k) → MapsTo G (m+1) := by
  induction k with
  | zero => exact fun h => h
  | succ k ih =>
    intro h
    have small : Fintype.card V < size ((m+k)+2) := by unfold size at bound ⊢; omega
    have upper : (m+k)+2 = (m+1)+(k+1) := by omega
    have lower : (m+k)+1 = (m+1)+k := by omega
    have source : MapsTo G ((m+k)+2) := upper.symm ▸ h
    exact ih (lower ▸ descend small source)

/-- F₅ suffices for every higher-order Andrásfai fold of a support of Vega16. -/
theorem reduce_to_five {V : Type*} [Fintype V] {G : V → V → Prop}
    (bound : Fintype.card V ≤ 16) (k : Nat) (h : MapsTo G (5+k)) : MapsTo G 5 :=
  reduce_to_order 4 (by unfold size; omega) k h

end W160CircleOrder
