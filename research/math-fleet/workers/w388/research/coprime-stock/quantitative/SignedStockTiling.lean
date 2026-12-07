import SignedStock157
import SignedTilingCore

/-! A minimum stock of coprime sites on all translates, at the previously
verified logarithmically improved Jacobsthal scale. The quantitative analytic
inputs and the numeric surplus come from the cited donor chain. -/
namespace W388ScaledStock
open Filter GainVariable687 Transfert687 JacobsthalExtension687
open W388SignedStock W388SignedTiling
open scoped Topology

theorem arbitrary_windows_157 :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) →
      (P.card:ℝ) ≤ (x:ℝ)/Real.log x → ∀ (a : ℕ → ℕ) (t H : ℕ),
      ((H / length ((157/1000:ℝ)/2) x : ℕ):ℝ) * (C * stockUnit ((157/1000:ℝ)/2) x) ≤
        ((sites P a t H).card : ℝ) := by
  obtain ⟨C, pos, stock⟩ := signed_157
  refine ⟨C,pos,?_⟩
  filter_upwards [stock] with x previous
  intro P primes small a t H
  apply stock_window
  intro u
  rw [translate_card P (fun p hp => (primes p hp).pos)]
  have same : first P (shifted a u) (length ((157/1000:ℝ)/2) x) =
      signedSurvivors P (length ((157/1000:ℝ)/2) x) (shifted a u) := by
    ext i
    simp only [first,signedSurvivors,Finset.mem_filter]
  rw [same]
  exact previous P primes small (shifted a u)

theorem primorial_windows_157 :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ (a : ℕ → ℕ) (t H : ℕ),
      ((H / length ((157/1000:ℝ)/2) x : ℕ):ℝ) * (C * stockUnit ((157/1000:ℝ)/2) x) ≤
        ((sites x.primesLE a t H).card : ℝ) := by
  obtain ⟨C, pos, stock⟩ := primorial_157
  refine ⟨C,pos,?_⟩
  filter_upwards [stock] with x previous
  intro a t H
  apply stock_window
  intro u
  rw [translate_card x.primesLE (fun p hp => (Nat.mem_primesLE.mp hp).2.pos)]
  have same : first x.primesLE (shifted a u) (length ((157/1000:ℝ)/2) x) =
      survivors x (length ((157/1000:ℝ)/2) x) (shifted a u) := by
    ext i
    simp only [first,survivors,Finset.mem_filter]
  rw [same]
  exact previous (shifted a u)

theorem coprime_windows_157 :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ (n : ℕ), n ≠ 0 →
      (n.primeFactors.card:ℝ) ≤ (x:ℝ)/Real.log x → ∀ t H : ℕ,
      ((H / length ((157/1000:ℝ)/2) x : ℕ):ℝ) * (C * stockUnit ((157/1000:ℝ)/2) x) ≤
        ((units n t H).card : ℝ) := by
  obtain ⟨C,pos,stock⟩ := arbitrary_windows_157
  refine ⟨C,pos,?_⟩
  filter_upwards [stock] with x previous
  intro n hn small t H
  rw [← zero_rows hn]
  exact previous n.primeFactors (fun _ hp => (Nat.mem_primeFactors.mp hp).1)
    small (fun _ => 0) t H

theorem block_positive {d : ℝ} (hone : d≤1) :
    ∀ᶠ x : ℕ in atTop, 0 < length d x := by
  have grows : Tendsto (fun x : ℕ => Real.log (x:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [grows.eventually_ge_atTop 2,eventually_ge_atTop (1:ℕ)] with x hx hx'
  have hxpos : (0:ℝ)<x := by exact_mod_cast (show 0<x by omega)
  have Lpos : 0 < Real.log (x:ℝ) := by linarith
  have exponent : (Real.log (x:ℝ))^d ≤ Real.log x := by
    simpa using Real.rpow_le_rpow_of_exponent_le (show 1≤Real.log (x:ℝ) by linarith) hone
  have topgt : 1 < top d x := by
    unfold top
    apply (one_lt_div (Real.rpow_pos_of_pos Lpos d)).mpr
    linarith [Real.log_le_sub_one_of_pos hxpos]
  have posTop : 0 < top d x := by linarith
  have logTop := Real.log_pos topgt
  unfold length
  apply Nat.floor_pos.mpr
  apply (one_le_div (sq_pos_of_pos logTop)).mpr
  exact pow_le_pow_left₀ logTop.le (by linarith [Real.log_le_sub_one_of_pos posTop]) 2

theorem coprime_density_157 :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ x : ℕ in atTop, ∀ (n : ℕ), n ≠ 0 →
      (n.primeFactors.card:ℝ) ≤ (x:ℝ)/Real.log x → ∀ t H : ℕ,
      length ((157/1000:ℝ)/2) x ≤ H →
      D*(H:ℝ)*(Real.log (Real.log x)/(Real.log x)^2) ≤ ((units n t H).card : ℝ) := by
  obtain ⟨C,hC,stock⟩ := coprime_windows_157
  have grows : Tendsto (fun x : ℕ => Real.log (x:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let d : ℝ := (157/1000)/2
  refine ⟨C/2,by positivity,?_⟩
  filter_upwards [stock,grows.eventually_ge_atTop 2,block_positive (d:=d) (by norm_num [d])] with x bound hx hN
  intro n hn size t H enough
  let N := length d x
  have Npos : (0:ℝ)<N := by exact_mod_cast hN
  have Lpos : 0 < Real.log (x:ℝ) := by linarith
  have LLpos := Real.log_nonneg (show 1≤Real.log (x:ℝ) by linarith)
  have Bpos : 0≤C*stockUnit d x := by
    unfold stockUnit classUnit
    positivity
  calc
    (C/2)*(H:ℝ)*(Real.log (Real.log x)/(Real.log x)^2) =
        (H:ℝ)/(2*(N:ℝ))*(C*stockUnit d x) := by
      change _ = (H:ℝ)/(2*(N:ℝ))*(C*((N:ℝ)/Real.log x*(Real.log (Real.log x)/Real.log x)))
      field_simp [Npos.ne',Lpos.ne'] <;> ring
    _ ≤ ((H/N:ℕ):ℝ)*(C*stockUnit d x) :=
      mul_le_mul_of_nonneg_right (half_blocks hN enough) Bpos
    _ ≤ _ := bound n hn size t H

theorem coprime_rank_157 :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ x : ℕ in atTop, ∀ (n : ℕ), n ≠ 0 →
      (n.primeFactors.card:ℝ) ≤ (x:ℝ)/Real.log x → ∀ t H r : ℕ,
      length ((157/1000:ℝ)/2) x ≤ H →
      (r:ℝ)*(Real.log x)^2 ≤ D*(H:ℝ)*Real.log (Real.log x) →
      r ≤ (units n t H).card := by
  obtain ⟨D,pos,stock⟩ := coprime_density_157
  have grows : Tendsto (fun x : ℕ => Real.log (x:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨D,pos,?_⟩
  filter_upwards [stock,grows.eventually_ge_atTop 1] with x bound hx
  intro n hn size t H r enough rank
  have hL : 0<Real.log (x:ℝ) := by linarith
  have lower : (r:ℝ) ≤ D*(H:ℝ)*(Real.log (Real.log x)/(Real.log x)^2) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀ (sq_pos_of_pos hL)).mpr rank
  exact_mod_cast lower.trans (bound n hn size t H enough)

#print axioms block_positive
#print axioms coprime_density_157
#print axioms coprime_rank_157
#print axioms coprime_windows_157
#print axioms arbitrary_windows_157
#print axioms primorial_windows_157
end W388ScaledStock
