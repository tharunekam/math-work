import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.OfFn
import Mathlib.Order.Interval.Finset.Fin

/-! From a four-term-progression-free set to ordered positions and interval constraints.
The affine pullback is the one already proved in the canonical reduction. -/

namespace FourAP90

/-- An upper bound on the size of a 4-AP-free set in [1,m]. -/
def IntervalBound (m b : ℕ) : Prop :=
  ∀ T : Finset ℕ, T ⊆ Finset.Icc 1 m → (T : Set ℕ).IsAPOfLengthFree 4 → T.card ≤ b

/-- Coordinates are numbered starting at one after translating by this offset. -/
private theorem shift_bounds {first x last width : Nat}
    (hfirst : 1 ≤ first) (hleft : first ≤ x) (hright : x ≤ last)
    (hwidth : last < first + width) :
    1 ≤ x - (first - 1) ∧ x - (first - 1) ≤ width ∧
      (first - 1) + 1 * (x - (first - 1)) = x := by
  omega

/-- All ordered selections inherit upper bounds on every translated block. -/
theorem position_gap {S : Finset ℕ} {k m b : ℕ} (p : Fin k ↪o ℕ)
    (hmem : ∀ i, p i ∈ S) (hpos : ∀ i, 1 ≤ p i)
    (hfree : (S : Set ℕ).IsAPOfLengthFree 4) (hbound : IntervalBound m b)
    {i j : Fin k} (_hij : i ≤ j) (hcount : b < j.val + 1 - i.val) :
    p i + m ≤ p j := by
  classical
  by_contra! hshort
  let R := (Finset.Icc 1 m).filter (fun u => (p i - 1) + 1 * u ∈ S)
  have hR : R.card ≤ b :=
    hbound R (Finset.filter_subset _ _)
      (OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4.isAPFree_pullback
        (S := S) (M := m) (a := p i - 1) (d := 1) hfree (by decide)).1
  have hs : (Finset.Icc i j).card ≤ R.card := by
    apply Finset.card_le_card_of_injOn (fun u : Fin k => p u - (p i - 1))
    · intro u hu
      obtain ⟨hiu, huj⟩ := Finset.mem_Icc.mp hu
      obtain ⟨hlo, hhi, he⟩ := shift_bounds (hpos i) (p.monotone hiu) (p.monotone huj) hshort
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, hhi⟩, he.symm ▸ hmem u⟩
    · intro u hu v hv he
      have hu' := p.monotone (Finset.mem_Icc.mp hu).1
      have hv' := p.monotone (Finset.mem_Icc.mp hv).1
      change p u - (p i - 1) = p v - (p i - 1) at he
      apply p.injective
      omega
  have hh : j.val + 1 - i.val ≤ b := by simpa only [Fin.card_Icc] using hs.trans hR
  omega

/-- A canonical progression-free set cannot contain all terms of a positive-step progression.
The finite-image proof is the forward direction of mucoucah's canonical R40 apFree_iff. -/
/-- A nontrivial progression cannot lie in a progression-free set. -/
theorem no_terms {S : Finset ℕ} {k a d : ℕ} (hfree : (S : Set ℕ).IsAPOfLengthFree k)
    (hk : 1 < k) (hd : 0 < d) : ¬ ∀ i < k, a + i*d ∈ S := by
  intro hterms
  let f (i : ℕ) := a + i*d
  let T := (Finset.range k).image f
  have hf : Function.Injective f := fun _ _ h =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
  have hT : (T : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
    ext x
    simp [T, f]
  have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
  have hsub : (T : Set ℕ) ⊆ (S : Set ℕ) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hterms i (Finset.mem_range.mp hi)
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  exact hk'.not_ge (hfree _ hsub ⟨a, d, by simp [hcard], hT⟩)

/-- A fixed-cardinality search may work with an increasing list of positions.
If b+1 of those positions fit strictly before p(i)+m, they contradict r₄(m) ≤ b. -/
theorem select_positions {n k : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 n)
    (hfree : (S : Set ℕ).IsAPOfLengthFree 4) (hk : k ≤ S.card) :
    ∃ p : Fin k ↪o ℕ,
      (∀ i, p i ∈ S ∧ 1 ≤ p i ∧ p i ≤ n) ∧
      (List.ofFn p).length = k ∧ (List.ofFn p).Pairwise (· < ·) ∧
      (∀ a d : ℕ, 0 < d → ¬ (a ∈ List.ofFn p ∧ a + d ∈ List.ofFn p ∧
        a + 2*d ∈ List.ofFn p ∧ a + 3*d ∈ List.ofFn p)) ∧
      ∀ i j : Fin k, i ≤ j → ∀ m b : ℕ, IntervalBound m b →
        b < j.val + 1 - i.val → p i + m ≤ p j := by
  let p : Fin k ↪o ℕ := S.orderEmbOfCardLe hk
  have hp (i : Fin k) : p i ∈ S := S.orderEmbOfCardLe_mem hk i
  have hb (i : Fin k) := Finset.mem_Icc.mp (hS (hp i))
  refine ⟨p, fun i => ⟨hp i, hb i⟩, List.length_ofFn,
    List.pairwise_ofFn.mpr (fun {_ _} h => p.strictMono h), ?_, ?_⟩
  · intro a d hd h
    have sub (x : ℕ) (hx : x ∈ List.ofFn p) : x ∈ S := by
      obtain ⟨t, rfl⟩ := (List.mem_ofFn' p x).mp hx
      exact hp t
    apply no_terms (k := 4) (a := a) hfree (by decide) hd
    intro t ht
    obtain rfl | rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    · simpa using sub _ h.1
    · simpa using sub _ h.2.1
    · exact sub _ h.2.2.1
    · exact sub _ h.2.2.2
  · intro i j hij m b hm hcount
    exact position_gap p hp (fun t => (hb t).1) hfree hm hij hcount

end FourAP90
