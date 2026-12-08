import OriginalFrequentCyclicEnergy
import CyclicGridIndexLaw

namespace E138Regularity.Higher
open Finset Complex Polynomial OMA.PhysicalPolarization
open scoped BigOperators

/-- Pack an arbitrary set of genuine good starts into a single grid of
pairwise disjoint original q-progressions. The selected portion covers
at least half the original density of good starts. -/
theorem genuine_disjoint_progression_grid {p K:ℕ} [Fact p.Prime]
    (length:0<K) (fit:K≤p) (q:ZMod p) (nonzero:q≠0) (V:Finset (ZMod p)) :
    ∃ (a:ZMod p) (J:Finset (Fin (p/K))),
      (V.card:ℝ)≤2*(K:ℝ)*(J.card:ℝ) ∧
      (∀ j∈J,a+q*((j.val*K:ℕ):ZMod p)∈V) ∧
      Function.Injective (fun (z:Fin (p/K)×Fin K)=>
        a+q*((z.1.val*K+z.2.val:ℕ):ZMod p)) := by
  classical
  let shift (j:Fin (p/K)):=Equiv.addRight (q*((j.val*K:ℕ):ZMod p))
  let score (t:ZMod p):ℝ:=if t∈V then 1 else 0
  obtain ⟨a,weighted⟩:=some_grid_retains_total_score (univ:Finset (Fin (p/K))) shift score
  let J:Finset (Fin (p/K)):=univ.filter fun j=>shift j a∈V
  have mark : (∑ j:Fin (p/K),score (shift j a))=J.card := by
    simp [score,J,Finset.sum_boole]
  have mass : ((p/K:ℕ):ℝ)*(V.card:ℝ)≤(p:ℝ)*(J.card:ℝ) := by
    have wm:=weighted
    change ((univ:Finset (Fin (p/K))).card:ℝ)*(∑ x,score x) ≤
      (Fintype.card (ZMod p):ℝ)*(∑ j:Fin (p/K),score (shift j a)) at wm
    rw [mark] at wm
    simpa [score,Finset.sum_boole,ZMod.card] using wm
  have halfN:=true_grid_half_cover length fit
  have half:(p:ℝ)≤2*((K:ℝ)*((p/K:ℕ):ℝ)):=by exact_mod_cast halfN
  have scale:=mul_le_mul_of_nonneg_left mass (by positivity : 0≤2*(K:ℝ))
  have left:=mul_le_mul_of_nonneg_right half (by positivity : 0≤(V.card:ℝ))
  have cover : (V.card:ℝ)≤2*(K:ℝ)*(J.card:ℝ) := by
    have hp:(0:ℝ)<p:=by exact_mod_cast (Fact.out:p.Prime).pos
    by_contra! bad
    have strict:=mul_lt_mul_of_pos_left bad hp
    nlinarith only [strict,left,scale]
  refine ⟨a,J,cover,fun j hj=>(mem_filter.mp hj).2,?_⟩
  exact original_grid_index_injective a q nonzero

end E138Regularity.Higher
