import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card

namespace OMA.Erdos13Upper

open Finset

/-- Every element is compared only with elements strictly above it. -/
def Admissible (r : ℕ) (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b : Fin r → ℕ, (∀ i, b i ∈ S) → (∀ i, a < b i) → ¬a ∣ ∑ i, b i

private lemma adm_subset {r : ℕ} {S T : Finset ℕ} (h : Admissible r S)
    (sub : T ⊆ S) : Admissible r T :=
  fun a ha b hb hlt => h a (sub ha) b (fun i => sub (hb i)) hlt

/-- Potential used to pay once for each exceptional small modulus. -/
def moduli (r : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (range (100*r)).filter (fun q => ∃ a ∈ S, q ∣ a)

private lemma moduli_drop {r a q : ℕ} {S : Finset ℕ} (ha : a ∈ S)
    (hq : q < 100*r) (hd : q ∣ a) (havoid : ∀ x ∈ S.erase a, ¬q ∣ x) :
    (moduli r (S.erase a)).card < (moduli r S).card := by
  classical
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro k hk
    obtain ⟨hb, x, hx, hdx⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨hb, x, mem_of_mem_erase hx, hdx⟩
  · intro eq
    have hs : q ∈ moduli r S := mem_filter.mpr ⟨mem_range.mpr hq, a, ha, hd⟩
    rw [← eq] at hs
    obtain ⟨_, x, hx, hdx⟩ := mem_filter.mp hs
    exact havoid x hx hdx

/-- The least member is either dispensable at the cost of one modulus, or the
weighted estimate already holds for this suffix. -/
def SuffixStep (r m K : ℕ) : Prop :=
  ∀ (S : Finset ℕ), (∀ x ∈ S, (r+1)*m < 2*x ∧ x ≤ (r+1)*m) →
    Admissible r S → S.Nonempty →
    (r+1)*S.card ≤ r*m + (S.filter (r*m < ·)).card + K ∨
    ∃ a ∈ S, ∃ q < 100*r, q ∣ a ∧ ∀ x ∈ S.erase a, ¬q ∣ x

theorem descend {r m K : ℕ} (step : SuffixStep r m K) (S : Finset ℕ)
    (interval : ∀ x ∈ S, (r+1)*m < 2*x ∧ x ≤ (r+1)*m)
    (adm : Admissible r S) :
    (r+1)*S.card ≤ r*m + (S.filter (r*m < ·)).card + K + (r+1)*(moduli r S).card := by
  classical
  induction S using Finset.strongInductionOn with
  | H S ih =>
    by_cases hn : S.Nonempty
    · rcases step S interval adm hn with good | ⟨a, ha, q, hq, hd, hex⟩
      · omega
      · have sub := Finset.erase_subset a S
        have recur := ih (S.erase a) (Finset.erase_ssubset ha)
          (fun x hx => interval x (sub hx)) (adm_subset adm sub)
        have drop := moduli_drop ha hq hd hex
        have paid := Nat.mul_le_mul_left (r+1) (Nat.succ_le_of_lt drop)
        have top_bound : ((S.erase a).filter (r*m < ·)).card ≤ (S.filter (r*m < ·)).card :=
          Finset.card_le_card (fun x hx => mem_filter.mpr
            ⟨sub (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩)
        have sc : S.card = (S.erase a).card + 1 := (Finset.card_erase_add_one ha).symm
        rw [sc, Nat.mul_add, Nat.mul_one]
        rw [Nat.mul_succ] at paid
        omega
    · have h : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      simp [h]

theorem upper_of_step {r : ℕ} (K : ℕ)
    (steps : ∀ m, SuffixStep r m K) :
    ∃ C : ℕ, ∀ (m : ℕ) (A : Finset ℕ), A ⊆ Icc 1 ((r+1)*m) → Admissible r A →
      (r+1)*(A.filter (fun x => (r+1)*m < 2*x)).card ≤
        r*m + (Ioc (r*m) ((r+1)*m) ∩ A).card + C := by
  classical
  refine ⟨K+(r+1)*(100*r), ?_⟩
  intro m A sub adm
  let S := A.filter (fun x => (r+1)*m < 2*x)
  have small : (moduli r S).card ≤ 100*r := by
    simpa using Finset.card_le_card (Finset.filter_subset _ (range (100*r)))
  have bound := descend (steps m) S
    (fun x hx => ⟨(mem_filter.mp hx).2, (mem_Icc.mp (sub (mem_filter.mp hx).1)).2⟩)
    (adm_subset adm (Finset.filter_subset _ _))
  have top : (S.filter (r*m < ·)).card ≤ (Ioc (r*m) ((r+1)*m) ∩ A).card := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hs, above⟩ := mem_filter.mp hx
    have ha := (mem_filter.mp hs).1
    exact mem_inter.mpr ⟨mem_Ioc.mpr ⟨above, (mem_Icc.mp (sub ha)).2⟩, ha⟩
  have budget := Nat.mul_le_mul_left (r+1) small
  change (r+1)*S.card ≤ _
  omega

end OMA.Erdos13Upper
