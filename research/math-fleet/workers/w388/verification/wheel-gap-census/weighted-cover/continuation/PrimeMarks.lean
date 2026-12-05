import FormalConjectures.ErdosProblems.«687»
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Prime markers inside an actual covered interval

The finite kernel of the displaced-prime bound puts all marked prime indices
into a union of single reduced arithmetic progressions. Both directions from
any contained point are allowed. The analytic estimates enter after this file.
-/

namespace WheelPrimeMarks

def indices (x H : ℕ) : Finset ℕ := (Finset.Ioc x H).filter Nat.Prime

def eligible (a : ℕ → ℕ) (x c d : ℕ) : Finset ℕ :=
  (Finset.range (x+1)).filter fun q =>
    q.Prime ∧ ¬(a q ≡ c [MOD q]) ∧ ¬q ∣ d

def position (right : Bool) (c t : ℕ) : ℕ := if right then c+t else c-t

private theorem pos_cong (right : Bool) {q c t : ℕ} (fit : right = false → t ≤ c) :
    position right c t ≡ c [MOD q] ↔ q ∣ t := by
  cases right with
  | false =>
    have ht := fit rfl
    change c-t ≡ c [MOD q] ↔ q ∣ t
    rw [Nat.modEq_iff_dvd' (Nat.sub_le _ _)]
    have e : c-(c-t)=t := by omega
    rw [e]
  | true =>
    change c+t ≡ c [MOD q] ↔ q ∣ t
    have test := Nat.modEq_iff_dvd' (Nat.le_add_right c t) (n := q)
    constructor
    · intro h
      simpa using test.mp h.symm
    · intro h
      exact (test.mpr (by simpa using h)).symm

private theorem cancel_position (right : Bool) {q c t v : ℕ}
    (ht : right = false → t ≤ c) (hv : right = false → v ≤ c)
    (h : position right c t ≡ position right c v [MOD q]) : t ≡ v [MOD q] := by
  cases right with
  | false =>
    change c-t ≡ c-v [MOD q] at h
    apply Nat.ModEq.add_left_cancel h
    rw [Nat.sub_add_cancel (ht rfl), Nat.sub_add_cancel (hv rfl)]
  | true =>
    exact Nat.ModEq.add_left_cancel' c h

/-- Honest reduced progression capacity for any actual assignment covering the interval. -/
theorem capacity {a : ℕ → ℕ} {x N c d H : ℕ} (right : Bool)
    (cover : ∀ m ∈ Finset.Icc 1 N, ∃ q ≤ x, q.Prime ∧ m ≡ a q [MOD q])
    (hc : c ∈ Finset.Icc 1 N)
    (room : if right then c+d*H ≤ N else d*H < c)
    (absorbed : ∀ q ≤ x, q.Prime → q ∣ d → ¬(a q ≡ c [MOD q])) :
    ∃ r : ℕ → ℕ, (∀ q ∈ eligible a x c d, q.Coprime (r q)) ∧
      (indices x H).card ≤ ∑ q ∈ eligible a x c d,
        ((indices x H).filter fun p => p ≡ r q [MOD q]).card := by
  classical
  let P := indices x H
  let F (q : ℕ) := P.filter fun p => position right c (d*p) ≡ a q [MOD q]
  let r (q : ℕ) := if h : (F q).Nonempty then h.choose else 1
  have data {p : ℕ} (hp : p ∈ P) : x < p ∧ p ≤ H ∧ p.Prime := by
    simpa [P,indices,and_assoc] using hp
  have fit {p : ℕ} (hp : p ∈ P) (b : right = false) : d*p ≤ c := by
    have hle := Nat.mul_le_mul_left d (data hp).2.1
    simp [b] at room
    omega
  have inside {p : ℕ} (hp : p ∈ P) : position right c (d*p) ∈ Finset.Icc 1 N := by
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hc
    have hle := Nat.mul_le_mul_left d (data hp).2.1
    cases right <;> simp [position] at room ⊢ <;> omega
  have rmem {q : ℕ} (h : (F q).Nonempty) : r q ∈ F q := by
    dsimp only [r]
    rw [dif_pos h]
    exact h.choose_spec
  have distinct {q p : ℕ} (qx : q ≤ x) (hq : q.Prime) (hp : p ∈ P) : ¬q ∣ p := by
    intro hd
    have bad := (Nat.prime_dvd_prime_iff_eq hq (data hp).2.2).mp hd
    have := (data hp).1
    omega
  refine ⟨r, ?_, ?_⟩
  · intro q hq
    obtain ⟨qr,qp,-,-⟩ := Finset.mem_filter.mp hq
    have qx : q ≤ x := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using qr
    by_cases h : (F q).Nonempty
    · exact qp.coprime_iff_not_dvd.mpr (distinct qx qp (Finset.mem_filter.mp (rmem h)).1)
    · simp [r,h]
  · let prog (q : ℕ) := P.filter fun p => p ≡ r q [MOD q]
    have sub : P ⊆ (eligible a x c d).biUnion prog := by
      intro p hp
      obtain ⟨q,qx,qp,hit⟩ := cover _ (inside hp)
      have iffCenter := pos_cong right (q := q) (fit hp)
      have nd : ¬q ∣ d := by
        intro hd
        exact absorbed q qx qp hd (hit.symm.trans (iffCenter.mpr (dvd_mul_of_dvd_left hd p)))
      have nc : ¬(a q ≡ c [MOD q]) := by
        intro eq
        exact (qp.dvd_mul.mp (iffCenter.mp (hit.trans eq))).elim nd (distinct qx qp hp)
      have he : q ∈ eligible a x c d := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega),qp,nc,nd⟩
      have nonempty : (F q).Nonempty := ⟨p,Finset.mem_filter.mpr ⟨hp,hit⟩⟩
      obtain ⟨hr,hitR⟩ := Finset.mem_filter.mp (rmem nonempty)
      have congr := cancel_position right (fit hp) (fit hr) (hit.trans hitR.symm)
      have cd : q.Coprime d := qp.coprime_iff_not_dvd.mpr nd
      exact Finset.mem_biUnion.mpr ⟨q,he,Finset.mem_filter.mpr
        ⟨hp,Nat.ModEq.cancel_left_of_coprime cd congr⟩⟩
    exact (Finset.card_le_card sub).trans Finset.card_biUnion_le

/-- Bind one original Green/Erdős witness, uniformly over center, multiplier and direction. -/
theorem canonical_capacity {x N : ℕ} (h : Green46.IsCoveredByResidues x N) :
    ∃ a : ℕ → ℕ, (∀ m ∈ Finset.Icc 1 N, ∃ q ≤ x, q.Prime ∧ m ≡ a q [MOD q]) ∧
      ∀ (right : Bool) (c d H : ℕ), c ∈ Finset.Icc 1 N →
        (if right then c+d*H ≤ N else d*H < c) →
        (∀ q ≤ x, q.Prime → q ∣ d → ¬(a q ≡ c [MOD q])) →
        ∃ r : ℕ → ℕ, (∀ q ∈ eligible a x c d, q.Coprime (r q)) ∧
          (indices x H).card ≤ ∑ q ∈ eligible a x c d,
            ((indices x H).filter fun p => p ≡ r q [MOD q]).card := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a,ha,fun right _ _ _ hc room hd => capacity right ha hc room hd⟩

#print axioms capacity
#print axioms canonical_capacity

end WheelPrimeMarks
