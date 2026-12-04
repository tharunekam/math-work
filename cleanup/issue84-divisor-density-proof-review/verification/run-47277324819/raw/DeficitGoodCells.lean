import DeficitBandLimit
import GoodCells
import TwoPrimeBlocks

/-! The portion of a deficit band with bounded small-prime part meeting two prime blocks. -/

namespace A382837Density

open Finset Filter A071324.Density A071324.PrimeShell
open scoped Topology BigOperators

def hasTwoPrimes (R S : ℕ) : Prop :=
  ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ b ≤ R ∧ a ∣ S ∧ b ∣ S

noncomputable def deficitGood (t : ℝ) (i C R : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 ((squareLevel i)^C)).filter (fun S =>
    smoothPart (squareLevel i) S = S ∧ squareBand t i S ∧ hasTwoPrimes R S)

theorem mem_deficitGood {t : ℝ} {i C R S : ℕ} : S ∈ deficitGood t i C R ↔
    1 ≤ S ∧ S ≤ (squareLevel i)^C ∧ smoothPart (squareLevel i) S = S ∧
      squareBand t i S ∧ hasTwoPrimes R S := by
  classical
  simp only [deficitGood,mem_filter,mem_Icc,and_assoc]

theorem deficitGood_disjoint (t : ℝ) (i C R : ℕ) :
    DisjointOnPos (deficitGood t i C R) (inValuationCell (squareLevel i)) := by
  intro S hS T hT hne n hn ha hb
  have h1 := (smoothPart_eq_iff_cell hn (mem_deficitGood.mp hS).2.2.1).mpr ha
  have h2 := (smoothPart_eq_iff_cell hn (mem_deficitGood.mp hT).2.2.1).mpr hb
  exact hne (h1.symm.trans h2)

theorem squareBand_smoothPart (t : ℝ) (i : ℕ) {n : ℕ} (hn : 0 < n) :
    squareBand t i n ↔ squareBand t i (smoothPart (squareLevel i) n) := by
  have h : deficitCutoff (squareLevel i) n =
      deficitCutoff (squareLevel i) (smoothPart (squareLevel i) n) :=
    deficitCutoff_congr (fun _ hd hY => dvd_smoothPart_iff hd hY hn)
  simp only [squareBand,h]

theorem deficit_cell_subset {t : ℝ} {i C R S n : ℕ} (hS : S ∈ deficitGood t i C R)
    (hn : 0 < n) (hcell : inValuationCell (squareLevel i) S n) : squareBand t i n := by
  obtain ⟨_,_,hf,hB,_⟩ := mem_deficitGood.mp hS
  apply (squareBand_smoothPart t i hn).mpr
  rwa [(smoothPart_eq_iff_cell hn hf).mpr hcell]

theorem sum_deficitGoodMeans_ge {t ε : ℝ} {i C R₁ R : ℕ} (hY : 2 ≤ squareLevel i)
    (hC : 0 < C) (hsmall : (4:ℝ)/C ≤ ε/4) (hR : R₁ ≤ R) (hRY : R ≤ squareLevel i)
    (hblocks : ∀ᶠ N in atTop, freq (fun n => shellZero 1 R₁ n ∨ shellZero R₁ R n) N < ε/4) :
    squareBandMean t i - ε/2 ≤ ∑ S ∈ deficitGood t i C R,
      periodMean (inValuationCell (squareLevel i) S) (valuationCellModulus (squareLevel i) S) := by
  let Y := squareLevel i
  let large := fun n => Y^C < smoothPart Y n
  let avoid := fun n => shellZero 1 R₁ n ∨ shellZero R₁ R n
  let bad := fun n => large n ∨ avoid n
  apply sum_cell_density_ge_of_bad_bound (deficitGood t i C R) (inValuationCell Y)
    (fun S => periodMean (inValuationCell Y S) (valuationCellModulus Y S))
    (squareBand t i) bad (squareBandMean t i) (ε/2)
    (deficitGood_disjoint t i C R) (fun S _ => tendsto_freq_valuationCell Y S)
    (squareBand_tendsto t i)
  · filter_upwards [hblocks,eventually_gt_atTop (0 : ℕ)] with N hb hn
    have hl : freq large N ≤ 4/(C:ℝ) := by
      simpa only [freq,tally,large] using smoothPart_bad_fraction_le Y C N hY hC hn
    have hu := freq_cover bad large avoid N (fun _ _ h => h)
    change freq avoid N < ε/4 at hb
    linarith
  · intro n hn hb
    by_cases hbad : bad n
    · exact Or.inr hbad
    · have hsize : smoothPart Y n ≤ Y^C := le_of_not_gt (fun h => hbad (Or.inl h))
      have hhit : ¬avoid n := fun h => hbad (Or.inr h)
      have hf := smoothPart_idem Y n
      refine Or.inl ⟨smoothPart Y n,mem_deficitGood.mpr ⟨smoothPart_pos Y n,hsize,hf,
        (squareBand_smoothPart t i hn).mp hb,two_primes_of_blocks hR hRY hn hhit⟩,
        (smoothPart_eq_iff_cell hn hf).mp rfl⟩

/-- Summing eventual upper bounds with an arbitrarily small slack across a finite family. -/
theorem eventually_sum_upper (s : Finset ℕ) (v : ℕ → ℕ → ℝ) (a : ℕ → ℝ)
    (h : ∀ k ∈ s, ∀ u : ℝ, 0 < u → ∀ᶠ N in atTop, v k N ≤ a k + u) :
    ∀ u : ℝ, 0 < u → ∀ᶠ N in atTop, (∑ k ∈ s, v k N) ≤ (∑ k ∈ s, a k) + u := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty =>
    intro _ u hu
    exact .of_forall (fun _ => by simpa only [sum_empty,zero_add] using hu.le)
  | @insert x s hx ih =>
    intro h u hu
    have hu' : 0 < u/2 := by positivity
    have h1 := h x (mem_insert_self x s) (u/2) hu'
    have h2 := ih (fun k hk => h k (mem_insert_of_mem hk)) (u/2) hu'
    filter_upwards [h1,h2] with N h1N h2N
    simp only [sum_insert hx]
    linarith

theorem eventually_selectedUnion_bad_le_half (s : Finset ℕ) (F : ℕ → ℕ → Prop)
    (e : ℕ → ℝ) (bad : ℕ → Prop) (hdis : DisjointOnPos s F)
    (hpos : 0 < ∑ k ∈ s, e k)
    (hb : ∀ k ∈ s, ∀ u : ℝ, 0 < u → ∀ᶠ N in atTop,
      freq (fun n => F k n ∧ bad n) N ≤ (3/16:ℝ) * e k + u) :
    ∀ᶠ N in atTop, freq (fun n => finiteUnion s F n ∧ bad n) N ≤ (∑ k ∈ s,e k)/2 := by
  let H := fun k n => F k n ∧ bad n
  have hdisH : DisjointOnPos s H :=
    fun i hi j hj hij n hn hI hJ => hdis i hi j hj hij n hn hI.1 hJ.1
  have hf (N : ℕ) : freq (fun n => finiteUnion s F n ∧ bad n) N = ∑ k ∈ s, freq (H k) N := by
    rw [← freq_finiteUnion s H hdisH]
    apply freq_congr_positive
    intro n _
    constructor
    · rintro ⟨⟨k,hk,hkF⟩,hn⟩
      exact ⟨k,hk,hkF,hn⟩
    · rintro ⟨k,hk,hkF,hn⟩
      exact ⟨⟨k,hk,hkF⟩,hn⟩
  have hu : 0 < (∑ k ∈ s,e k)/4 := by linarith
  have hs := eventually_sum_upper s (fun k => freq (H k)) (fun k => (3/16:ℝ)*e k) hb _ hu
  filter_upwards [hs] with N hN
  rw [hf]
  rw [← Finset.mul_sum] at hN
  linarith

end A382837Density
