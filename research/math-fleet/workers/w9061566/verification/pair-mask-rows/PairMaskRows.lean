import Mathlib

/-! Pair-mask inequalities for actual membership indicators and finite sum/difference fibers. -/

namespace Erdos28.PairMask

open Finset

abbrev Pair := ℕ × ℕ

def bit (T : Finset ℕ) (a : ℕ) : ℤ := if a ∈ T then 1 else 0

def active (T : Finset ℕ) (p : Pair) : Prop := p.1 ∈ T ∧ p.2 ∈ T

instance (T : Finset ℕ) (p : Pair) : Decidable (active T p) :=
  inferInstanceAs (Decidable (p.1 ∈ T ∧ p.2 ∈ T))

def lowerTerm (T : Finset ℕ) (mask : Pair → Bool) (p : Pair) : ℤ :=
  if p.1 = p.2 then bit T p.1 else
    if mask p then bit T p.1 + bit T p.2 - 1 else 0

def upperTerm (T : Finset ℕ) (mask : Pair → Bool) (p : Pair) : ℤ :=
  if mask p then bit T p.1 else bit T p.2

theorem pointwise (T : Finset ℕ) (lower upper : Pair → Bool) (p : Pair) :
    lowerTerm T lower p ≤ bit T p.1 * bit T p.2 ∧
    bit T p.1 * bit T p.2 ≤ upperTerm T upper p := by
  rcases p with ⟨a,b⟩
  by_cases h : a = b
  · subst b
    by_cases ha : a ∈ T <;> simp [bit, lowerTerm, upperTerm, ha]
  · by_cases ha : a ∈ T <;> by_cases hb : b ∈ T <;>
      by_cases hl : lower (a,b) = true <;> by_cases hu : upper (a,b) = true <;>
      norm_num [bit, lowerTerm, upperTerm, ha, hb, h, hl, hu]

/-- The masks can be chosen independently at every site. Any nonnegative integer
weight may be used, including the ordered-pair multiplicities one and two. -/
theorem weighted_bounds (T : Finset ℕ) (P : Finset Pair) (w : Pair → ℤ)
    (hw : ∀ p ∈ P, 0 ≤ w p) (lower upper : Pair → Bool) :
    (∑ p ∈ P, w p * lowerTerm T lower p) ≤
        (∑ p ∈ P.filter (active T), w p) ∧
      (∑ p ∈ P.filter (active T), w p) ≤ (∑ p ∈ P, w p * upperTerm T upper p) := by
  classical
  have eqn : (∑ p ∈ P.filter (active T), w p) =
      ∑ p ∈ P, w p * (bit T p.1 * bit T p.2) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases a : p.1 ∈ T <;> by_cases b : p.2 ∈ T <;> simp [active, bit, a, b]
  rw [eqn]
  exact ⟨Finset.sum_le_sum fun p hp =>
      mul_le_mul_of_nonneg_left (pointwise T lower upper p).1 (hw p hp),
    Finset.sum_le_sum fun p hp =>
      mul_le_mul_of_nonneg_left (pointwise T lower upper p).2 (hw p hp)⟩

def sumWeight (p : Pair) : ℤ := if p.1 = p.2 then 1 else 2

def sumSites (N s : ℕ) : Finset Pair :=
  (((Finset.Iic N) ×ˢ (Finset.Iic N)).filter (fun p : Pair => p.1+p.2=s)).filter
    (fun p => p.1≤p.2)

def diffSites (N h : ℕ) : Finset Pair :=
  ((Finset.Iic N) ×ˢ (Finset.Iic N)).filter (fun p : Pair => p.2=p.1+h)

def sumFiber (T : Finset ℕ) (s : ℕ) : Finset Pair :=
  (T ×ˢ T).filter (fun p : Pair => p.1+p.2=s)

def diffFiber (T : Finset ℕ) (h : ℕ) : Finset Pair :=
  (T ×ˢ T).filter (fun p : Pair => p.2=p.1+h)

private theorem upper_triangle_card (Q : Finset Pair)
    (swap : ∀ a b, (a,b) ∈ Q ↔ (b,a) ∈ Q) :
    (∑ p ∈ Q.filter (fun p => p.1 ≤ p.2), sumWeight p) = (Q.card : ℤ) := by
  classical
  let A := Q.filter (fun p => p.1 ≤ p.2)
  let B := Q.filter (fun p => ¬p.1 ≤ p.2)
  have part : A.card + B.card = Q.card := Finset.card_filter_add_card_filter_not _
  have bij : (A.filter (fun p => p.1 ≠ p.2)).card = B.card := by
    apply Finset.card_equiv (Equiv.prodComm ℕ ℕ)
    rintro ⟨a,b⟩
    change ((a,b) ∈ A.filter (fun p => p.1 ≠ p.2)) ↔ ((b,a) ∈ B)
    simp only [A, B, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hx,hle⟩,hne⟩
      exact ⟨(swap a b).mp hx, by omega⟩
    · rintro ⟨hx,hn⟩
      exact ⟨⟨(swap a b).mpr hx, by omega⟩, by omega⟩
  have off : (∑ p ∈ A, if p.1 ≠ p.2 then (1:ℤ) else 0) =
      ((A.filter (fun p => p.1 ≠ p.2)).card : ℤ) := by
    calc
      _ = ∑ _p ∈ A.filter (fun p => p.1 ≠ p.2), (1:ℤ) := (Finset.sum_filter ..).symm
      _ = _ := by simp
  change (∑ p ∈ A, sumWeight p) = _
  calc
    _ = ∑ p ∈ A, ((1 : ℤ) + if p.1 ≠ p.2 then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases h : p.1 = p.2 <;> simp [sumWeight, h]
    _ = (A.card : ℤ) + ((A.filter (fun p => p.1 ≠ p.2)).card : ℤ) := by
      rw [Finset.sum_add_distrib, off]
      simp
    _ = _ := by rw [bij, ← Nat.cast_add, part]

theorem sum_rows (T : Finset ℕ) (N s : ℕ) (contained : ∀ a ∈ T, a ≤ N)
    (lower upper : Pair → Bool) :
    (∑ p ∈ sumSites N s, sumWeight p * lowerTerm T lower p) ≤ ((sumFiber T s).card : ℤ) ∧
    ((sumFiber T s).card : ℤ) ≤ (∑ p ∈ sumSites N s, sumWeight p * upperTerm T upper p) := by
  classical
  have idSites : (sumSites N s).filter (active T) =
      (sumFiber T s).filter (fun p => p.1≤p.2) := by
    ext ⟨a,b⟩
    simp only [sumSites, sumFiber, active, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic]
    constructor
    · rintro ⟨⟨⟨_,hs⟩,hle⟩,hab⟩
      exact ⟨⟨hab,hs⟩,hle⟩
    · rintro ⟨⟨⟨ha,hb⟩,hs⟩,hle⟩
      exact ⟨⟨⟨⟨contained a ha,contained b hb⟩,hs⟩,hle⟩,ha,hb⟩
  have symmFiber : ∀ a b, (a,b) ∈ sumFiber T s ↔ (b,a) ∈ sumFiber T s := by
    intro a b
    simp [sumFiber, Nat.add_comm, and_comm]
  have h := weighted_bounds T (sumSites N s) sumWeight
    (fun p _ => by by_cases he : p.1=p.2 <;> simp [sumWeight, he]) lower upper
  rwa [idSites, upper_triangle_card _ symmFiber] at h

theorem difference_rows (T : Finset ℕ) (N h : ℕ) (contained : ∀ a ∈ T, a ≤ N)
    (lower upper : Pair → Bool) :
    (∑ p ∈ diffSites N h, lowerTerm T lower p) ≤ ((diffFiber T h).card : ℤ) ∧
    ((diffFiber T h).card : ℤ) ≤ (∑ p ∈ diffSites N h, upperTerm T upper p) := by
  classical
  have idSites : (diffSites N h).filter (active T) = diffFiber T h := by
    ext ⟨a,b⟩
    simp only [diffSites, diffFiber, active, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic]
    constructor
    · rintro ⟨⟨_,hd⟩,hab⟩
      exact ⟨hab,hd⟩
    · rintro ⟨⟨ha,hb⟩,hd⟩
      exact ⟨⟨⟨contained a ha,contained b hb⟩,hd⟩,ha,hb⟩
  have b := weighted_bounds T (diffSites N h) (fun _ => 1)
    (fun _ _ => by decide) lower upper
  simpa [idSites] using b

end Erdos28.PairMask

#print axioms Erdos28.PairMask.weighted_bounds
