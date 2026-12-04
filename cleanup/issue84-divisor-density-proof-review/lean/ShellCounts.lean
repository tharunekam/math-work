import ActualShellSeparation
import CellCoprimality
import CRTDensity
import FiniteBandCells

namespace A071324.PrimeShell

open Finset Filter A071324.Density
open scoped Topology BigOperators

theorem shellZero_periodic (Y Z : ℕ) :
    Function.Periodic (shellZero Y Z) (shellModulus Y Z) := by
  intro n
  apply propext
  unfold shellZero
  exact forall_congr' fun p => forall_congr' fun hp =>
    not_congr (Nat.dvd_add_iff_left (dvd_shellModulus hp)).symm

theorem fixedShell_periodic {Y Z p : ℕ} (hp : p ∈ primesBetween Y Z) :
    Function.Periodic (fixedShell Y Z p) (p * shellModulus Y Z) := by
  intro n
  apply propext
  have hsq : p^2 ∣ p * shellModulus Y Z := by
    rw [pow_two]
    exact Nat.mul_dvd_mul_left p (dvd_shellModulus hp)
  have hpdiv : p ∣ p * shellModulus Y Z := dvd_mul_right p _
  have hqdiv {q : ℕ} (hq : q ∈ primesBetween Y Z) :
      q ∣ p * shellModulus Y Z := dvd_mul_of_dvd_right (dvd_shellModulus hq) p
  unfold fixedShell
  rw [← Nat.dvd_add_iff_left hpdiv, ← Nat.dvd_add_iff_left hsq]
  have hr : (∀ q ∈ primesBetween Y Z, q ≠ p → ¬q ∣ n + p * shellModulus Y Z) ↔
      (∀ q ∈ primesBetween Y Z, q ≠ p → ¬q ∣ n) := by
    exact forall_congr' fun q => forall_congr' fun hq =>
      forall_congr' fun _ => not_congr (Nat.dvd_add_iff_left (hqdiv hq)).symm
  rw [hr]

theorem shellZero_periodMean (Y Z : ℕ) :
    periodMean (shellZero Y Z) (shellModulus Y Z) = emptyShellWeight Y Z := by
  classical
  have he : shellZero Y Z = (shellModulus Y Z).Coprime := by
    funext n
    exact propext ((shellZero_iff_coprime Y Z n).trans Nat.coprime_comm)
  have hc (L : ℕ) : periodCount L.Coprime L = L.totient := by
    unfold periodCount
    rw [Nat.totient_eq_card_coprime] <;> apply congrArg Finset.card <;>
      ext k <;> simp only [mem_filter]
  rw [he, periodMean, hc]
  exact totient_shellModulus_div_eq_weight Y Z

/-- Multiplication by p bijects coprime residues below L with the required
valuation-one classes below pL. The common numerator is the totient of L. -/
theorem fixedShell_periodCount {Y Z p : ℕ} (hp : p ∈ primesBetween Y Z) :
    periodCount (fixedShell Y Z p) (p * shellModulus Y Z) = (shellModulus Y Z).totient := by
  classical
  let L := shellModulus Y Z
  have pp := (mem_filter.mp hp).2
  have he : (range (p*L)).filter (fixedShell Y Z p) =
      ((range L).filter L.Coprime).image (p * ·) := by
    ext n
    constructor
    · intro h
      obtain ⟨hn, hf⟩ := mem_filter.mp h
      obtain ⟨m, rfl⟩ := hf.1
      have hm : m < L := by
        by_contra! hle
        exact (not_le_of_gt (mem_range.mp hn)) (Nat.mul_le_mul_left p hle)
      exact mem_image.mpr ⟨m, mem_filter.mpr ⟨mem_range.mpr hm,
        (fixedShell_mul_iff hp m).mp hf⟩, rfl⟩
    · intro h
      obtain ⟨m, hm, rfl⟩ := mem_image.mp h
      obtain ⟨hl,hc⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hl) pp.pos),
        (fixedShell_mul_iff hp m).mpr hc⟩
  change ((range (p*L)).filter (fixedShell Y Z p)).card = L.totient
  rw [he, card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left pp.pos h)]
  exact (Nat.totient_eq_card_coprime L).symm

theorem fixedShell_periodMean {Y Z p : ℕ} (hp : p ∈ primesBetween Y Z) :
    periodMean (fixedShell Y Z p) (p * shellModulus Y Z) = emptyShellWeight Y Z / (p : ℝ) := by
  rw [periodMean, fixedShell_periodCount hp, Nat.cast_mul, ← totient_shellModulus_div_eq_weight,
    div_div, mul_comm (p : ℝ)]

private theorem eligible_shell {Y U V Z p : ℕ} (hYU : Y ≤ U) (hVZ : V ≤ Z)
    (hp : p ∈ primesBetween U V) : p ∈ primesBetween Y Z := by
  obtain ⟨hr, pp⟩ := mem_filter.mp hp
  obtain ⟨lo,hi⟩ := mem_Ioc.mp hr
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_le_of_lt hYU lo, hi.trans hVZ⟩,pp⟩

theorem tendsto_inter_shellOne {P : ℕ → Prop} {m Y U V Z : ℕ}
    (hm : 0 < m) (hp : Function.Periodic P m) (hYU : Y ≤ U) (hVZ : V ≤ Z)
    (hc : ∀ p ∈ primesBetween U V, m.Coprime (p * shellModulus Y Z)) :
    Tendsto (freq (fun n => P n ∧ shellOne Y U V Z n)) atTop
      (𝓝 (periodMean P m * (emptyShellWeight Y Z * reciprocalMass U V))) := by
  classical
  let F (p n : ℕ) := P n ∧ fixedShell Y Z p n
  let w (p : ℕ) := periodMean P m * (emptyShellWeight Y Z / (p : ℝ))
  have hdis : DisjointOnPos (primesBetween U V) F := by
    intro p hps q hqs hpq n _ hpn hqn
    exact hpn.2.2.2 q (eligible_shell hYU hVZ hqs) hpq.symm hqn.2.1
  have hlim (p : ℕ) (hps : p ∈ primesBetween U V) : Tendsto (freq (F p)) atTop (𝓝 (w p)) := by
    have hh := eligible_shell hYU hVZ hps
    have hpos := (mem_filter.mp hps).2.pos
    simpa only [F, w, fixedShell_periodMean hh] using
      (A071324.CRT.tendsto_freq_inter hm (Nat.mul_pos hpos (shellModulus_pos Y Z))
        hp (fixedShell_periodic hh) (hc p hps))
  have h := tendsto_freq_finiteUnion (primesBetween U V) F w hdis hlim
  have hfun : (fun n => P n ∧ shellOne Y U V Z n) = finiteUnion (primesBetween U V) F := by
    funext n
    apply propext
    constructor
    · rintro ⟨hP,p,hp',hfix⟩
      exact ⟨p,hp',hP,hfix⟩
    · rintro ⟨p,hp',hP,hfix⟩
      exact ⟨hP,p,hp',hfix⟩
  have hw : (∑ p ∈ primesBetween U V, w p) =
      periodMean P m * (emptyShellWeight Y Z * reciprocalMass U V) := by
    simp [w, reciprocalMass, Finset.mul_sum, div_eq_mul_inv, mul_assoc]
  rw [hfun, ← hw]
  exact h

theorem tendsto_shellZero (Y Z : ℕ) :
    Tendsto (freq (shellZero Y Z)) atTop (𝓝 (emptyShellWeight Y Z)) := by
  simpa only [shellZero_periodMean] using
    tendsto_freq_periodic (shellModulus_pos Y Z) (shellZero_periodic Y Z)

theorem tendsto_shellOne {Y U V Z : ℕ} (hYU : Y ≤ U) (hVZ : V ≤ Z) :
    Tendsto (freq (shellOne Y U V Z)) atTop (𝓝 (emptyShellWeight Y Z * reciprocalMass U V)) := by
  have h := tendsto_inter_shellOne (P := fun _ => True) (m := 1)
    (by decide) (fun _ => rfl) hYU hVZ (fun _ _ => Nat.coprime_one_left _)
  simpa [periodMean, periodCount] using h

noncomputable def armWeight (empty : Bool) (Y U V : ℕ) : ℝ :=
  if empty then emptyShellWeight Y (32*V)
  else emptyShellWeight Y (32*V) * reciprocalMass U V

/-- Exact density of a fixed prefix valuation cell intersected with either arm. -/
theorem tendsto_selectedShell_cell (empty : Bool) (Y U V S : ℕ) (hYU : Y ≤ U) :
    Tendsto (freq (fun n => inValuationCell Y S n ∧ selectedShell empty Y U V n)) atTop
      (𝓝 (periodMean (inValuationCell Y S) (valuationCellModulus Y S) * armWeight empty Y U V)) := by
  have hm : 0 < valuationCellModulus Y S :=
    prod_pos fun p hp => pow_pos (mem_filter.mp hp).2.pos _
  cases empty with
  | false =>
    simp only [selectedShell, armWeight, Bool.false_eq_true, ↓reduceIte]
    apply tendsto_inter_shellOne hm (inValuationCell_periodic Y S) hYU (by omega)
    intro p hp
    obtain ⟨hi,pp⟩ := mem_filter.mp hp
    exact valuationCellModulus_coprime_prime_mul_shellModulus pp
      (lt_of_le_of_lt hYU (mem_Ioc.mp hi).1)
  | true =>
    simpa only [selectedShell, armWeight, ↓reduceIte, shellZero_periodMean] using
      A071324.CRT.tendsto_freq_inter hm (shellModulus_pos Y (32*V))
        (inValuationCell_periodic Y S) (shellZero_periodic Y (32*V))
        (valuationCellModulus_coprime_shellModulus Y S (32*V))

end A071324.PrimeShell
