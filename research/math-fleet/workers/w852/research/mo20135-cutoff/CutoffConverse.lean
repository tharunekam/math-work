import Cutoff

/-! Finite block-pair reconstruction gives the converse for every factorial-speed class. -/

namespace MO20135Cutoff

open Filter OMA.S_mo_20135

/-- Consecutive blocks of size at most h give q² labelled induced graphs,
each of order at most 2h.  Every distinct pair occurs in one of the charts. -/
theorem block_bound (A : GraphClass) (k : ℕ → ℕ) (n q h B : ℕ)
    (hpos : 0 < h) (room : n ≤ q * h) (window : 2 * h ≤ k n)
    (cap : ∀ m ≤ n, speed A m ≤ B) :
    speed (through A k) n ≤ B ^ (q * q) := by
  classical
  let label (x : Fin n) : Fin q :=
    ⟨x.val / h, (Nat.div_lt_iff_lt_mul hpos).2 (x.isLt.trans_le room)⟩
  let chartSet (ij : Fin q × Fin q) : Set (Fin n) :=
    {x | label x = ij.1 ∨ label x = ij.2}
  let m (ij : Fin q × Fin q) := Fintype.card (chartSet ij)
  let en (ij : Fin q × Fin q) : chartSet ij ≃ Fin (m ij) := Fintype.equivFin _
  let chart (ij : Fin q × Fin q) : Fin (m ij) ↪ Fin n :=
    (en ij).symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ chartSet ij))
  have mlen (ij : Fin q × Fin q) : m ij ≤ 2 * h := by
    let code (x : chartSet ij) : Bool × Fin h :=
      (decide (label x.val = ij.1), ⟨x.val.val % h, Nat.mod_lt _ hpos⟩)
    have inj : Function.Injective code := by
      intro x y eq
      have sameFlag := congrArg (fun z : Bool × Fin h ↦ z.1) eq
      change decide (label x.val = ij.1) = decide (label y.val = ij.1) at sameFlag
      have sameLabel : label x.val = label y.val := by
        by_cases hx : label x.val = ij.1
        · have hy : label y.val = ij.1 := by
            by_contra hn
            simp [hx, hn] at sameFlag
          exact hx.trans hy.symm
        · have hy : label y.val ≠ ij.1 := by
            intro he
            simp [hx, he] at sameFlag
          exact (x.property.resolve_left hx).trans (y.property.resolve_left hy).symm
      have quot := congrArg Fin.val sameLabel
      change x.val.val / h = y.val.val / h at quot
      have remn := congrArg (fun z : Bool × Fin h ↦ z.2.val) eq
      change x.val.val % h = y.val.val % h at remn
      apply Subtype.ext
      apply Fin.ext
      calc
        x.val.val = x.val.val % h + h * (x.val.val / h) := (Nat.mod_add_div _ _).symm
        _ = y.val.val % h + h * (y.val.val / h) := by rw [quot, remn]
        _ = y.val.val := Nat.mod_add_div _ _
    have hi := Fintype.card_le_of_injective code inj
    simpa [m, Fintype.card_prod] using hi
  have covers (x y : Fin n) (_hne : x ≠ y) :
      ∃ (ij : Fin q × Fin q) (a b : Fin (m ij)), chart ij a = x ∧ chart ij b = y := by
    let ij := (label x, label y)
    let u : chartSet ij := ⟨x, Or.inl rfl⟩
    let v : chartSet ij := ⟨y, Or.inr rfl⟩
    refine ⟨ij, en ij u, en ij v, ?_, ?_⟩
    · change ((en ij).symm (en ij u)).val = x
      rw [Equiv.symm_apply_apply]
    · change ((en ij).symm (en ij v)).val = y
      rw [Equiv.symm_apply_apply]
  have mn (ij : Fin q × Fin q) : m ij ≤ n := by
    have bound := Fintype.card_le_of_injective (chart ij) (chart ij).injective
    simpa only [Fintype.card_fin] using bound
  calc
    speed (through A k) n ≤ ∏ ij, speed A (m ij) :=
      cover_bound A k n m chart (fun ij ↦ (mlen ij).trans window) covers
    _ ≤ ∏ _ij : Fin q × Fin q, B := Finset.prod_le_prod' fun ij _ ↦ cap _ (mn ij)
    _ = B ^ (q * q) := by simp [Fintype.card_prod]

/-- A single eventual factorial bound controls every smaller order, including
the finite initial segment where the original estimate was unrestricted. -/
theorem uniform_factorial_cap (A : GraphClass) (ha : factorialSpeed A) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ m ≤ n, speed A m ≤ n ^ (C * n) := by
  obtain ⟨C, h⟩ := ha
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  let prefix := (Finset.range N).sup (speed A)
  refine ⟨C + 1, ?_⟩
  filter_upwards [eventually_ge_atTop prefix, eventually_ge_atTop 2] with n hn htwo
  intro m hmn
  by_cases large : N ≤ m
  · calc
      speed A m ≤ m ^ (C * m) := hN m large
      _ ≤ n ^ (C * m) := Nat.pow_le_pow_left hmn _
      _ ≤ n ^ ((C + 1) * n) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul (by omega) hmn)
  · have first : speed A m ≤ prefix := Finset.le_sup (f := speed A) (Finset.mem_range.mpr (by omega))
    have exp : 1 ≤ (C + 1) * n := by nlinarith
    have hp := Nat.pow_le_pow_right (by omega : 0 < n) exp
    exact first.trans (hn.trans (by simpa only [pow_one] using hp))

theorem necessary_sublinear (A : GraphClass) (ha : factorialSpeed A)
    (k : ℕ → ℕ) (super : superfactorialSpeed (through A k)) : SmallCut k := by
  obtain ⟨C, uniform⟩ := uniform_factorial_cap A ha
  intro D
  let q := 4 * D
  let t := C * (q * q)
  filter_upwards [uniform, super (t + 1), eventually_ge_atTop (2 * D + 2)] with n all high hn
  by_contra! fails
  have hk : 2 ≤ k n := by
    by_contra! little
    have sm := Nat.mul_le_mul_left D (show k n ≤ 1 by omega)
    simp only [Nat.mul_one] at sm
    omega
  have hp : 0 < k n / 2 := by omega
  have window : 2 * (k n / 2) ≤ k n := by omega
  have sizes : k n ≤ 4 * (k n / 2) := by omega
  have room : n ≤ q * (k n / 2) := calc
    n ≤ D * k n := fails.le
    _ ≤ D * (4 * (k n / 2)) := Nat.mul_le_mul_left D sizes
    _ = q * (k n / 2) := by dsimp [q]; ring
  have low := block_bound A k n q (k n / 2) (n ^ (C * n)) hp room window all
  have exp : C * n * (q * q) = t * n := by dsimp [t]; ring
  rw [← pow_mul, exp] at low
  have order : t * n < (t + 1) * n := by nlinarith
  have strict := Nat.pow_lt_pow_right (by omega : 1 < n) order
  omega

/-- A fixed W06 witness gives all sublinear cutoffs; any factorial class
with superfactorial local growth forces the same cutoff condition. -/
theorem classification (k : ℕ → ℕ) :
    (∃ A : GraphClass, Hereditary A ∧ factorialSpeed A ∧ superfactorialSpeed (through A k)) ↔
      SmallCut k := by
  constructor
  · rintro ⟨A, _, ha, hs⟩
    exact necessary_sublinear A ha k hs
  · intro small
    exact ⟨sparseClass, uniform_sublinear.1, uniform_sublinear.2.1,
      uniform_sublinear.2.2 k small⟩

end MO20135Cutoff
