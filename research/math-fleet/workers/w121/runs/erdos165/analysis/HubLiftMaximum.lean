import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace W121.HubLift

/-- Finite layers for the hub lift of an arbitrary base independence system. -/
def sizes {V : Type*} (P : Finset V → Prop) (N d : ℕ) : Set ℕ :=
  {k | ∃ (old : Fin N → Finset V) (hub : Fin d → Finset V),
    (∀ i, P (old i)) ∧ (∀ i j, Disjoint (old i) (hub j)) ∧
    k = (∑ i, (old i).card) + ∑ j, (hub j).card}

/-- If each old layer holds at most a objects and every old layer is
disjoint from every hub layer, optimize over their common available ground set. -/
private theorem capacity {N d q h a : ℕ} (hq : q ≤ h) (hqa : q ≤ a) :
    N*q+d*(h-q) ≤ d*h+(N-d)*a := by
  rcases le_total d N with hd | hN
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hd
    have hr : d * (h-q) + d*q = d*h := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hq]
    have hs := Nat.mul_le_mul_left s hqa
    simp only [Nat.add_sub_cancel_left]
    rw [Nat.add_mul]
    omega
  · have hs := Nat.mul_le_mul_right q hN
    have hr : d*(h-q) + d*q = d*h := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hq]
    rw [Nat.sub_eq_zero_of_le hN]
    omega

theorem lift_upper {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finset V → Prop) (N d a : ℕ) (ha : ∀ S, P S → S.card ≤ a) :
    ∀ k ∈ sizes P N d, k ≤ d * Fintype.card V + (N-d)*a := by
  classical
  rintro k ⟨old, hub, ho, hd, rfl⟩
  let B := Finset.univ.biUnion old
  let q := min a B.card
  have hB (i : Fin N) : old i ⊆ B := by
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
  have hq : q ≤ Fintype.card V := (min_le_right _ _).trans (Finset.card_le_univ B)
  have hqB : q ≤ B.card := min_le_right _ _
  have hcount (j : Fin d) : (hub j).card ≤ Fintype.card V-q := by
    have hsub : hub j ⊆ Finset.univ \ B := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hmem
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hmem
      exact Finset.disjoint_left.mp (hd i j) hi hx
    have hs := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at hs
    omega
  have hol (i : Fin N) : (old i).card ≤ q :=
    le_min (ha _ (ho i)) (Finset.card_le_card (hB i))
  have left : ∑ i, (old i).card ≤ N*q := by
    simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N)))
      (fun i _ => hol i))
  have right : ∑ j, (hub j).card ≤ d*(Fintype.card V-q) := by
    simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d)))
      (fun j _ => hcount j))
  exact (add_le_add left right).trans (capacity hq (min_le_left _ _))

/-- Exact independence number of the lifted system. Graph independence
is obtained by taking P to mean that the finite vertex set is independent. -/
theorem lift_maximum {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finset V → Prop) (N d : ℕ) (A : Finset V)
    (hempty : P ∅) (hA : P A) (hmax : ∀ S, P S → S.card ≤ A.card) :
    IsGreatest (sizes P N d) (d*Fintype.card V+(N-d)*A.card) := by
  classical
  refine ⟨?_, fun _ hk => lift_upper P N d A.card hmax _ hk⟩
  rcases le_total d N with hd | hN
  · refine ⟨fun _ => A, fun _ => Finset.univ \ A, fun _ => hA,
      fun _ _ => Finset.disjoint_sdiff, ?_⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    change d*Fintype.card V+(N-d)*A.card = N*A.card+d*(Fintype.card V-A.card)
    have hle := Finset.card_le_univ A
    have hr : d*(Fintype.card V-A.card)+d*A.card = d*Fintype.card V := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hle]
    have hs : (N-d)*A.card+d*A.card = N*A.card := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hd]
    omega
  · refine ⟨fun _ => ∅, fun _ => Finset.univ, fun _ => hempty, fun _ _ => by simp, ?_⟩
    simp [Nat.sub_eq_zero_of_le hN]

end W121.HubLift

#print axioms W121.HubLift.lift_maximum
