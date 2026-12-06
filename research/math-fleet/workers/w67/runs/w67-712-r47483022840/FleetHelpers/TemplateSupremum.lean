import FleetHelpers.TemplateSampling
import FleetHelpers.Codegree
import FleetHelpers.OrderedTripleCount
import FleetHelpers.BlowupDensity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

/-! The registered tetrahedron density is the supremum of the uniform finite template scores. -/

namespace FleetHelpers.TemplateSampling

open Finset Filter FleetHelpers.SaturatedTemplate FleetHelpers.Erdos712
open scoped Topology

/-- The score of every finite nonempty ternary rule with no four-colour tetrahedron.
The four letters in the forbidden pattern may coincide. -/
def uniformValues : Set ℝ := {v | ∃ (n : ℕ) (_ : 0 < n) (P : Fin n → Fin n → Fin n → Prop),
  Symmetry P ∧ Free P ∧ v = ((accepted P).card : ℝ) / (n : ℝ)^3}

private theorem family_rule {V : Type*} [DecidableEq V] (H : Finset (Finset V))
    (hu : H.IsUniform 3) (hf : ¬H.ContainsCompleteHypergraph 3 4) :
    Symmetry (fun i j k => ({i,j,k} : Finset V) ∈ H) ∧
    Free (fun i j k => ({i,j,k} : Finset V) ∈ H) := by
  classical
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i j k h
    simpa only [insert_comm j i] using h
  · intro i j k h
    simpa only [pair_comm k j] using h
  · rintro i j k l ⟨h₁,h₂,h₃,h₄⟩
    have sep {a b c : V} (h : ({a,b,c} : Finset V) ∈ H) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
      have size := hu _ h
      by_cases ab : a = b <;> by_cases ac : a = c <;> by_cases bc : b = c <;>
        simp_all [card_insert_of_notMem]
    exact hf (FleetHelpers.Codegree.complete_of_four_triples
      (sep h₁).1 (sep h₁).2.1 (sep h₂).2.1 (sep h₁).2.2 (sep h₂).2.2 (sep h₃).2.2 h₁ h₂ h₃ h₄)

private theorem scaled_limit {d : ℝ} (hd : HasDensity 4 3 d) :
    Tendsto (fun n : ℕ => 6*(Hypergraph.cliqueExtremalNumber n 3 4 : ℝ)/(n : ℝ)^3)
      atTop (𝓝 d) := by
  have factor (a : ℝ) : Tendsto (fun n : ℕ => 1 - a/(n : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat a)
  have lim := (hd.mul (factor 1)).mul (factor 2)
  simp only [mul_one] at lim
  apply lim.congr'
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have nc : (n-2)*((n-1)*n) = 6*n.choose 3 := by
    calc
      _ = n.descFactorial 3 := by simp [Nat.descFactorial]
      _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose]; rfl
  have cast := congrArg (fun k : ℕ => (k : ℝ)) nc
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (by omega : 2≤n),
    Nat.cast_sub (by omega : 1≤n),Nat.cast_one] at cast
  have choose : (n.choose 3 : ℝ) = (n : ℝ)*((n : ℝ)-1)*((n : ℝ)-2)/6 := by linarith only [cast]
  change ((Hypergraph.cliqueExtremalNumber n 3 4 : ℝ)/(n.choose 3 : ℝ)) *
    (1-1/(n : ℝ)) * (1-2/(n : ℝ)) = _
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have n1 : (n : ℝ)-1 ≠ 0 := by linarith only [hn3]
  have n2 : (n : ℝ)-2 ≠ 0 := by linarith only [hn3]
  rw [choose]
  field_simp [hn'.ne',n1,n2] <;> ring

/-- A bound on every finite repeated-colour template is sufficient and necessary
for an upper bound on the registered limiting density. -/
theorem density_isLUB {d : ℝ} (hd : HasDensity 4 3 d) : IsLUB uniformValues d := by
  classical
  constructor
  · rintro v ⟨n,hn,P,sym,free,rfl⟩
    letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    simpa only [Fintype.card_fin] using density sym free hd
  · intro b upper
    apply le_of_tendsto (scaled_limit hd)
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨H,hu,hf,sz⟩ := FleetHelpers.exists_cliqueExtremalNumber_family n (by decide : 3 ≤ 4)
    let P := fun i j k : Fin n => ({i,j,k} : Finset (Fin n)) ∈ H
    obtain ⟨sym,free⟩ := family_rule H hu hf
    have bound : 6*H.card ≤ (accepted P).card :=
      FleetHelpers.OrderedTripleCount.bound H hu P (fun _ _ _ h => h)
    have realBound : 6*(Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) ≤ ((accepted P).card : ℝ) := by
      rw [←sz]
      exact_mod_cast bound
    exact (div_le_div_of_nonneg_right realBound (by positivity)).trans
      (upper (show ((accepted P).card : ℝ)/(n : ℝ)^3 ∈ uniformValues from ⟨n,hn,P,sym,free,rfl⟩))

end FleetHelpers.TemplateSampling
