import FleetHelpers.LinkExtensionRegistered
import Mathlib.Tactic.FieldSimp

namespace FleetHelpers.LinkExtension

open Filter
open scoped Topology

private theorem cancel {a b p : ℝ} (pos : 0<p) (le : p*a≤p*b) : a≤b :=
  le_of_not_gt fun bad => (not_lt_of_ge le) (mul_lt_mul_of_pos_left bad pos)

private theorem pairs_cast (s : ℕ) :
    ((s+1).choose 2 : ℝ) = ((s+1 : ℕ) : ℝ)*(((s+1 : ℕ) : ℝ)-1)/2 := by
  have eq : 2*(s+1).choose 2 = (s+1)*s := by
    calc
      _ = (s+1).descFactorial 2 := by rw [Nat.descFactorial_eq_factorial_mul_choose]; rfl
      _ = _ := by simp [Nat.descFactorial,Nat.mul_comm]
  have cast : 2*((s+1).choose 2 : ℝ) = ((s+1 : ℕ) : ℝ)*(s : ℝ) := by exact_mod_cast eq
  push_cast at cast ⊢
  linarith only [cast]

private theorem remove_powers {r : ℕ} (hr : 2≤r) {n t E L F d : ℝ} (pos : 0<t)
    (h : F*(E*t^r+n*(t*(t-1)/2)*L*t^(r-2)) ≤ d*(n*t)^r) :
    t*(2*F*E+F*n*L-2*d*n^r) ≤ F*n*L := by
  have powers : t^r = t^(r-2)*t^2 := by rw [←pow_add,Nat.sub_add_cancel hr]
  rw [mul_pow,powers] at h
  have combined : t^(r-2)*(F*(E*t^2+n*(t*(t-1)/2)*L)) ≤ t^(r-2)*(d*n^r*t^2) := by
    convert h using 1 <;> ring
  have reduced := cancel (pow_pos pos (r-2)) combined
  apply cancel pos
  nlinarith only [reduced]

/-- The second term records an exact lower-rank extremal number before taking
any limit in the base order. The factor two clears the denominator. -/
theorem density_correction {m r k : ℕ} (hm : 0<m) (hr : 4≤r) (hk : r≤k)
    {d : ℝ} (hd : Tendsto (fun n : ℕ => (Hypergraph.cliqueExtremalNumber n r k : ℝ) / n.choose r)
      atTop (𝓝 d)) :
    2*(r.factorial : ℝ)*(Hypergraph.cliqueExtremalNumber (m+1) r k : ℝ) +
      (r.factorial : ℝ)*((m+1 : ℕ) : ℝ)*(Hypergraph.cliqueExtremalNumber m (r-2) (k-2) : ℝ)
      ≤ 2*d*((m+1 : ℕ) : ℝ)^r := by
  let n := m+1
  let E : ℝ := Hypergraph.cliqueExtremalNumber n r k
  let L : ℝ := Hypergraph.cliqueExtremalNumber m (r-2) (k-2)
  let F : ℝ := r.factorial
  change 2*F*E+F*(n : ℝ)*L ≤ 2*d*(n : ℝ)^r
  have step (s : ℕ) : ((s+1 : ℕ) : ℝ)*(2*F*E+F*(n : ℝ)*L-2*d*(n : ℝ)^r) ≤ F*(n : ℝ)*L := by
    let t := s+1
    have positive : (0 : ℝ)<t := Nat.cast_pos.mpr (Nat.succ_pos _)
    have bound : E*(t : ℝ)^r + (n : ℝ)*(t.choose 2 : ℝ)*L*(t : ℝ)^(r-2) ≤
        (Hypergraph.cliqueExtremalNumber (n*t) r k : ℝ) := by
      dsimp only [E,n,L]
      exact_mod_cast registered hm hr hk t
    have upper := FleetHelpers.extremalDensity_le_of_tendsto (n*t) (by omega : 2≤r) hk hd
    have size : 0 < ((n*t : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    have lifted := (div_le_iff₀ (pow_pos size r)).mp upper
    rw [Nat.cast_mul] at lifted
    have fc : 0≤F := Nat.cast_nonneg _
    have all := (mul_le_mul_of_nonneg_left bound fc).trans lifted
    have pair : (t.choose 2 : ℝ) = (t : ℝ)*((t : ℝ)-1)/2 := pairs_cast s
    rw [pair] at all
    exact remove_powers (by omega : 2≤r) positive all
  by_contra! bad
  have pos : 0 < 2*F*E+F*(n : ℝ)*L-2*d*(n : ℝ)^r := sub_pos.mpr bad
  obtain ⟨s,hs⟩ := exists_nat_gt (F*(n : ℝ)*L/(2*F*E+F*(n : ℝ)*L-2*d*(n : ℝ)^r))
  have larger := (div_lt_iff₀ pos).mp hs
  have next := step s
  push_cast at next
  nlinarith only [next,larger,pos]

end FleetHelpers.LinkExtension
