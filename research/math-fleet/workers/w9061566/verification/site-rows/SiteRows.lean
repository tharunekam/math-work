import H4FinalNative
import PairMaskRows

/-! One-hot coordinates for the 657 sum sites of the 53-point linear certificate. -/

open Finset AdditiveCombinatorics

namespace Erdos28.SiteRows

/-- The decoder indexes exactly these candidate counts at sum (s). -/
def slots (s : ℕ) : Finset ℕ :=
  (Finset.range 8).filter (fun r =>
    r ≤ s+1 ∧ r ≤ 657-s ∧ (s ≤ 328 → 0 < r) ∧ (s%2=1 → r%2=0) ∧
    (s=0 → r=1) ∧ (s=1 → r=2) ∧ (s=2 → r%2=1))

/-- The actual coordinate assignment for the one-hot variables. -/
noncomputable def z (T : Finset ℕ) (s j : ℕ) : ℤ :=
  if sumRep (T : Set ℕ) s = j then 1 else 0

theorem z_box (T : Finset ℕ) (s j : ℕ) : 0 ≤ z T s j ∧ z T s j ≤ 1 := by
  by_cases h : sumRep (T : Set ℕ) s = j
  · simp only [z,if_pos h]
    norm_num
  · simp only [z,if_neg h]
    norm_num

theorem count_mem (T : Finset ℕ) (contained : ∀ a ∈ T, a ≤ 328)
    (h0 : 0∈T) (h1 : 1∈T) (cov : ∀ s ≤ 328, 0 < sumRep (T : Set ℕ) s)
    (cap : ∀ s ≤ 656, sumRep (T : Set ℕ) s ≤ 7) (s : ℕ) (hs : s ≤ 656) :
    sumRep (T : Set ℕ) s ∈ slots s := by
  obtain ⟨hcap,hcov,heven,hl,hr⟩ := FinsetCollision.allowed_count T contained cov cap s hs
  obtain ⟨rz,ro,rt⟩ := FinsetCollision.initial_counts T h0 h1
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hl,hr,hcov,heven,?_,?_,?_⟩
  · rintro rfl; exact rz
  · rintro rfl; exact ro
  · rintro rfl; exact rt

/-- Simultaneously decodes every scalar coefficient table, including the mass,
sum-energy, moments, and parity coefficients. -/
theorem select (T : Finset ℕ) (s : ℕ) (mem : sumRep (T : Set ℕ) s ∈ slots s)
    (f : ℕ → ℤ) :
    (∑ j ∈ slots s, f j * z T s j) = f (sumRep (T : Set ℕ) s) := by
  classical
  calc
    _ = f (sumRep (T : Set ℕ) s) * z T s (sumRep (T : Set ℕ) s) := by
      apply Finset.sum_eq_single (sumRep (T : Set ℕ) s)
      · intro j _ hj
        simp only [z,if_neg (Ne.symm hj),mul_zero]
      · intro h
        exact False.elim (h mem)
    _ = _ := by simp [z]

theorem one (T : Finset ℕ) (s : ℕ) (mem : sumRep (T : Set ℕ) s ∈ slots s) :
    (∑ j ∈ slots s, z T s j) = 1 := by
  simpa using select T s mem (fun _ => 1)

theorem decode_count (T : Finset ℕ) (s : ℕ) (mem : sumRep (T : Set ℕ) s ∈ slots s) :
    (∑ j ∈ slots s, (j : ℤ) * z T s j) = (sumRep (T : Set ℕ) s : ℤ) :=
  select T s mem fun j => (j : ℤ)

theorem decode_square (T : Finset ℕ) (s : ℕ) (mem : sumRep (T : Set ℕ) s ∈ slots s) :
    (∑ j ∈ slots s, (j : ℤ)^2 * z T s j) = (sumRep (T : Set ℕ) s : ℤ)^2 :=
  select T s mem fun j => (j : ℤ)^2

theorem even_site_parity (T : Finset ℕ) (a : ℕ) :
    ((sumRep (T : Set ℕ) (2*a) % 2 : ℕ) : ℤ) = PairMask.bit T a := by
  classical
  rw [FinsetCollision.sumRep_parity]
  by_cases ha : a ∈ T
  · have diag : T.filter (fun b => b+b=2*a) = {a} := by
      ext b
      simp only [Finset.mem_filter,Finset.mem_singleton]
      constructor
      · rintro ⟨_,h⟩; omega
      · rintro rfl; exact ⟨ha,by omega⟩
    simp [diag,PairMask.bit,ha]
  · have diag : T.filter (fun b => b+b=2*a) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro b hb h
      have e : b=a := by omega
      exact ha (e ▸ hb)
    simp [diag,PairMask.bit,ha]

/-- The equality-row right side is precisely the membership bit at the diagonal. -/
theorem parity (T : Finset ℕ) (a : ℕ) (mem : sumRep (T : Set ℕ) (2*a) ∈ slots (2*a)) :
    (∑ j ∈ slots (2*a), ((j%2 : ℕ) : ℤ) * z T (2*a) j) = PairMask.bit T a :=
  (select T (2*a) mem (fun j => ((j%2 : ℕ) : ℤ))).trans (even_site_parity T a)

end Erdos28.SiteRows

#print axioms Erdos28.SiteRows.parity
#print axioms Erdos28.SiteRows.decode_square
