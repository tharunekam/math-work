module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.ByContra

public section

namespace W106.BlockCounting

open Finset

/-- Counting disjoint block fibres identifies at least one with no more than
the total number of sites divided by the number of blocks. -/
theorem exists_small_fibre (S : Finset ℕ) (block : ℕ → ℕ) {n : ℕ} (hn : 0 < n) :
    ∃ j < n, (S.filter fun t => block t = j).card ≤ S.card / n := by
  by_contra! hall
  have lower : (S.card / n + 1) * n ≤
      ∑ j ∈ range n, (S.filter fun t => block t = j).card := by
    calc
      _ = ∑ _j ∈ range n, (S.card / n + 1) := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun j hj => hall j (mem_range.mp hj)
  have upper : (∑ j ∈ range n, (S.filter fun t => block t = j).card) ≤ S.card := by
    rw [sum_card_fiberwise_eq_card_filter S (range n) block]
    exact card_filter_le _ _
  have strict : S.card < (S.card / n + 1) * n :=
    (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self (S.card / n))
  exact (not_le_of_gt strict) (lower.trans upper)

/-- In zero-based offsets the fibre by integer division is a block of exactly h sites. -/
theorem div_eq_block_iff {t h j : ℕ} (hh : 0 < h) :
    t / h = j ↔ j * h ≤ t ∧ t < (j+1) * h := by
  constructor
  · intro he
    exact ⟨(Nat.le_div_iff_mul_le hh).mp he.ge,
      (Nat.div_lt_iff_lt_mul hh).mp (by omega)⟩
  · rintro ⟨hlo, hhi⟩
    have := (Nat.le_div_iff_mul_le hh).mpr hlo
    have := (Nat.div_lt_iff_lt_mul hh).mpr hhi
    omega

/-- If the long interval has at most B residual sites, at least one whole
length-h subinterval has at most floor(B / floor(H / h)) residual sites. -/
theorem exists_short_block_under_cap (S : Finset ℕ) {H h B : ℕ}
    (hh : 0 < h) (hhH : h ≤ H) (hB : S.card ≤ B) :
    ∃ j < H / h, (j+1)*h ≤ H ∧
      (S ∩ Ico (j*h) ((j+1)*h)).card ≤ B / (H/h) := by
  have hn : 0 < H/h := Nat.div_pos hhH hh
  obtain ⟨j, hj, hs⟩ := exists_small_fibre S (fun t => t/h) hn
  have he : S.filter (fun t => t/h = j) = S ∩ Ico (j*h) ((j+1)*h) := by
    ext t
    simp only [mem_filter, mem_inter, mem_Ico, div_eq_block_iff hh]
  refine ⟨j, hj, (Nat.le_div_iff_mul_le hh).mp hj, ?_⟩
  rw [← he]
  exact hs.trans (Nat.div_le_div_right hB)

/-- The actual count of completed colour assignments, for a heterogeneous alphabet. -/
noncomputable def coveringAssignments {m : ℕ} {Colour : Fin m → Type*}
    [∀ i, Fintype (Colour i)] (row : (i : Fin m) → Fin m → Colour i) :
    Finset ((i : Fin m) → Colour i) := by
  classical
  exact univ.filter (fun a => ∀ t, ∃ i, a i = row i t)

@[simp] theorem mem_coveringAssignments {m : ℕ} {Colour : Fin m → Type*}
    [∀ i, Fintype (Colour i)] (row : (i : Fin m) → Fin m → Colour i)
    (a : (i : Fin m) → Colour i) :
    a ∈ coveringAssignments row ↔ ∀ t, ∃ i, a i = row i t := by
  classical
  simp [coveringAssignments]

/-- For m selected rows, each injective on the m sites, all m! permutations
give distinct full coverings. The rows may have different alphabets. -/
theorem factorial_le_coveringAssignments {m : ℕ} {Colour : Fin m → Type*}
    [∀ i, Fintype (Colour i)] (row : (i : Fin m) → Fin m → Colour i)
    (hinj : ∀ i, Function.Injective (row i)) :
    m.factorial ≤ (coveringAssignments row).card := by
  classical
  let encode : Equiv.Perm (Fin m) → ↥(coveringAssignments row) := fun σ =>
    ⟨fun i => row i (σ i), by
      apply mem_filter.mpr
      refine ⟨mem_univ _, fun t => ?_⟩
      obtain ⟨i, hi⟩ := σ.surjective t
      exact ⟨i, congrArg (row i) hi⟩⟩
  have hi : Function.Injective encode := by
    intro σ τ he
    apply Equiv.ext
    intro i
    apply hinj i
    exact congrFun (congrArg Subtype.val he) i
  simpa [Fintype.card_perm] using Fintype.card_le_of_injective encode hi

/-- A cap on each colour fibre bounds the maximum multiplicity of the permutation
encoding, even when a row takes the same value at different sites. -/
theorem factorial_le_coveringAssignments_mul_caps {m : ℕ} {Colour : Fin m → Type*}
    [∀ i, Fintype (Colour i)] [∀ i, DecidableEq (Colour i)]
    (row : (i : Fin m) → Fin m → Colour i) (M : Fin m → ℕ)
    (hM : ∀ i (c : Colour i), (univ.filter fun t => row i t = c).card ≤ M i) :
    m.factorial ≤ (coveringAssignments row).card * ∏ i, M i := by
  classical
  let f : Equiv.Perm (Fin m) → ((i : Fin m) → Colour i) := fun σ i => row i (σ i)
  let E := coveringAssignments row
  have hf : ∀ σ, f σ ∈ E := by
    intro σ
    apply (mem_coveringAssignments row (f σ)).mpr
    intro t
    obtain ⟨i, hi⟩ := σ.surjective t
    exact ⟨i, congrArg (row i) hi⟩
  have hbound (a : (i : Fin m) → Colour i) :
      (univ.filter fun σ => f σ = a).card ≤ ∏ i, M i := by
    let F := univ.filter fun σ => f σ = a
    let A := fun i => univ.filter (fun t => row i t = a i)
    let encode : ↥F → ((i : Fin m) → ↥(A i)) := fun σ i =>
      ⟨σ.val i, mem_filter.mpr ⟨mem_univ _, congrFun (mem_filter.mp σ.property).2 i⟩⟩
    have hi : Function.Injective encode := by
      intro σ τ he
      apply Subtype.ext
      apply Equiv.ext
      intro i
      exact congrArg Subtype.val (congrFun he i)
    calc
      _ = Fintype.card ↥F := (Fintype.card_coe F).symm
      _ ≤ Fintype.card ((i : Fin m) → ↥(A i)) := Fintype.card_le_of_injective encode hi
      _ = ∏ i, (A i).card := by simp [Fintype.card_pi]
      _ ≤ _ := Finset.prod_le_prod' fun i _ => hM i (a i)
  have hall : (univ.filter fun σ => f σ ∈ E) = (univ : Finset (Equiv.Perm (Fin m))) := by
    ext σ
    simp [hf]
  calc
    m.factorial = (univ : Finset (Equiv.Perm (Fin m))).card := by simp [Fintype.card_perm]
    _ = ∑ a ∈ E, (univ.filter fun σ => f σ = a).card := by
      rw [sum_card_fiberwise_eq_card_filter, hall]
    _ ≤ ∑ _a ∈ E, ∏ i, M i := sum_le_sum fun a _ => hbound a
    _ = _ := by simp [E, Nat.mul_comm]

#print axioms factorial_le_coveringAssignments_mul_caps

#print axioms exists_short_block_under_cap
#print axioms factorial_le_coveringAssignments

end W106.BlockCounting
