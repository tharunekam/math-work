import Mathlib

/-! Stabilization of finite projections for the dyadic rank caps of Erdős 1191(i).
The compactness argument with a fixed prefix follows the finite-coordinate
ultrafilter proof in W69Compact.exists_sequence_iff_all_prefixes. -/

namespace RankPrefixStabilization

open Filter Set

def cap (D k : ℕ) : ℕ := D * (k + 1) * 4 ^ k

/-- Only the marks with indices at most 2^H enter these tests. -/
structure FiniteRuler (D H : ℕ) (a : ℕ → ℕ) : Prop where
  increasing : ∀ i j, i < j → j ≤ 2 ^ H → a i < a j
  uniqueSums : ∀ i j u v, i ≤ 2 ^ H → j ≤ 2 ^ H → u ≤ 2 ^ H → v ≤ 2 ^ H →
    a i + a j = a u + a v → (i = u ∧ j = v) ∨ (i = v ∧ j = u)
  bounded : ∀ k, k ≤ H → a (2 ^ k) ≤ cap D k

structure InfiniteRuler (D : ℕ) (a : ℕ → ℕ) : Prop where
  increasing : StrictMono a
  uniqueSums : ∀ i j u v, a i + a j = a u + a v → (i = u ∧ j = v) ∨ (i = v ∧ j = u)
  bounded : ∀ k, a (2 ^ k) ≤ cap D k

def FiniteExtension {m : ℕ} (D H : ℕ) (p : Fin m → ℕ) : Prop :=
  ∃ a, FiniteRuler D H a ∧ ∀ i : Fin m, a i.val = p i

def InfiniteExtension {m : ℕ} (D : ℕ) (p : Fin m → ℕ) : Prop :=
  ∃ a, InfiniteRuler D a ∧ ∀ i : Fin m, a i.val = p i

private theorem pow_mono {j H : ℕ} (h : j ≤ H) : 2 ^ j ≤ (2 : ℕ) ^ H :=
  Nat.pow_le_pow_right (by decide) h

private theorem truncate {D h H m : ℕ} {p : Fin m → ℕ}
    (hh : h ≤ H) (ext : FiniteExtension D H p) : FiniteExtension D h p := by
  obtain ⟨a, ha, hp⟩ := ext
  refine ⟨a, ⟨?_, ?_, ?_⟩, hp⟩
  · intro i j hij hj
    exact ha.increasing i j hij (hj.trans (pow_mono hh))
  · intro i j u v hi hj hu hv hs
    exact ha.uniqueSums i j u v (hi.trans (pow_mono hh)) (hj.trans (pow_mono hh))
      (hu.trans (pow_mono hh)) (hv.trans (pow_mono hh)) hs
  · intro k hk
    exact ha.bounded k (hk.trans hh)

private theorem restrict_infinite {D m : ℕ} {p : Fin m → ℕ} (ext : InfiniteExtension D p)
    (H : ℕ) : FiniteExtension D H p := by
  obtain ⟨a, ha, hp⟩ := ext
  exact ⟨a, ⟨fun _ _ hij _ => ha.increasing hij,
    fun i j u v _ _ _ _ hs => ha.uniqueSums i j u v hs, fun k _ => ha.bounded k⟩, hp⟩

/-- All horizons may use unrelated tails, but the specified prefix is fixed. -/
theorem infiniteExtension_iff_all {m : ℕ} (D : ℕ) (p : Fin m → ℕ) :
    InfiniteExtension D p ↔ ∀ H, FiniteExtension D H p := by
  classical
  constructor
  · exact restrict_infinite
  intro allH
  choose w hw hp using allH
  let U := hyperfilter ℕ
  have large (i : ℕ) : ∀ᶠ H in (U : Filter ℕ), i ≤ H :=
    Nat.hyperfilter_le_atTop (eventually_ge_atTop i)
  have bounded (i : ℕ) : ∀ᶠ H in (U : Filter ℕ), w H i ≤ cap D i := by
    filter_upwards [large i] with H hi
    exact ((hw H).increasing i (2 ^ i) Nat.lt_two_pow_self (pow_mono hi)).le.trans
      ((hw H).bounded i hi)
  have stationary (i : ℕ) : ∃ x : ℕ, ∀ᶠ H in (U : Filter ℕ), w H i = x := by
    have hfin : ∀ᶠ H in (U : Filter ℕ), ∃ x ∈ Set.Iic (cap D i), w H i = x :=
      (bounded i).mono fun H hx => ⟨w H i, hx, rfl⟩
    obtain ⟨x, _, hx⟩ := (Ultrafilter.eventually_exists_mem_iff
      (f := U) (Set.finite_Iic (cap D i))).mp hfin
    exact ⟨x, hx⟩
  choose a ha using stationary
  have agree (M : ℕ) : ∃ H, M ≤ H ∧ ∀ i ≤ M, w H i = a i := by
    have h : ∀ᶠ H in (U : Filter ℕ), ∀ i ∈ Finset.range (M + 1), w H i = a i :=
      (eventually_all_finset _).2 fun i _ => ha i
    obtain ⟨H, hH, hh⟩ := ((large M).and h).exists
    exact ⟨H, hH, fun i hi => hh i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))⟩
  refine ⟨a, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j hij
    obtain ⟨H, hH, hh⟩ := agree j
    rw [← hh i hij.le, ← hh j le_rfl]
    exact (hw H).increasing i j hij (hH.trans Nat.lt_two_pow_self.le)
  · intro i j u v eqn
    let M := i + j + u + v
    obtain ⟨H, hH, hh⟩ := agree M
    have hi : i ≤ M := by dsimp [M]; omega
    have hj : j ≤ M := by dsimp [M]; omega
    have hu : u ≤ M := by dsimp [M]; omega
    have hv : v ≤ M := by dsimp [M]; omega
    rw [← hh i hi, ← hh j hj, ← hh u hu, ← hh v hv] at eqn
    have hM : M ≤ 2 ^ H := hH.trans Nat.lt_two_pow_self.le
    exact (hw H).uniqueSums i j u v (hi.trans hM) (hj.trans hM)
      (hu.trans hM) (hv.trans hM) eqn
  · intro k
    obtain ⟨H, hH, hh⟩ := agree (2 ^ k)
    rw [← hh (2 ^ k) le_rfl]
    exact (hw H).bounded k (Nat.lt_two_pow_self.le.trans hH)
  · intro i
    obtain ⟨H, _, hh⟩ := agree i.val
    exact (hh i.val le_rfl).symm.trans (hp H i)

/-- For each fixed coefficient and prefix length, from some finite horizon onward
the finite projections are exactly the prefixes of genuinely infinite capped Sidon
rulers. The horizon works for all prefixes of that length simultaneously. -/
theorem projected_sets_stabilize (D m : ℕ) :
    ∃ H₀ : ℕ, m ≤ H₀ ∧ ∀ H ≥ H₀, ∀ p : Fin m → ℕ,
      FiniteExtension D H p ↔ InfiniteExtension D p := by
  classical
  have separate (q : Fin m → Fin (cap D m + 1)) :
      ∃ N : ℕ, ∀ H ≥ N, FiniteExtension D H (fun i => (q i).val) →
        InfiniteExtension D (fun i => (q i).val) := by
    by_cases he : InfiniteExtension D (fun i => (q i).val)
    · exact ⟨0, fun _ _ _ => he⟩
    · have fail : ¬ ∀ H, FiniteExtension D H (fun i => (q i).val) :=
        fun allH => he ((infiniteExtension_iff_all D _).mpr allH)
      obtain ⟨N, hN⟩ := not_forall.mp fail
      exact ⟨N, fun _ hH ext => (hN (truncate hH ext)).elim⟩
  choose N hN using separate
  refine ⟨max m (Finset.univ.sup N), Nat.le_max_left _ _, ?_⟩
  intro H hH p
  constructor
  · intro ext
    have hm : m ≤ H := (Nat.le_max_left _ _).trans hH
    have bounded (i : Fin m) : p i ≤ cap D m := by
      obtain ⟨a, ha, hp⟩ := ext
      rw [← hp i]
      exact (ha.increasing i.val (2 ^ m) (i.isLt.trans Nat.lt_two_pow_self)
        (pow_mono hm)).le.trans (ha.bounded m hm)
    let q : Fin m → Fin (cap D m + 1) :=
      fun i => ⟨p i, Nat.lt_succ_of_le (bounded i)⟩
    have hsup : N q ≤ Finset.univ.sup N := Finset.le_sup (Finset.mem_univ q)
    exact hN q H (hsup.trans ((Nat.le_max_right _ _).trans hH)) ext
  · intro ext
    exact restrict_infinite ext H

end RankPrefixStabilization
