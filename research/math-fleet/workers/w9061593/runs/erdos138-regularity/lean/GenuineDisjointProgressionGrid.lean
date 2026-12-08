import OriginalFrequentCyclicEnergy
import PackedOriginalWindows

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
  have quotient : 1≤p/K := by exact (Nat.le_div_iff_mul_le length).mpr (by simpa using fit)
  have remainder:=Nat.mod_lt p length
  have euclid:=Nat.mod_add_div p K
  have halfN:p≤2*(K*(p/K)) := by
    have kl:K≤K*(p/K):=by simpa using Nat.mul_le_mul_left K quotient
    omega
  have half:(p:ℝ)≤2*((K:ℝ)*((p/K:ℕ):ℝ)):=by exact_mod_cast halfN
  have scale:=mul_le_mul_of_nonneg_left mass (by positivity : 0≤2*(K:ℝ))
  have left:=mul_le_mul_of_nonneg_right half (by positivity : 0≤(V.card:ℝ))
  have cover : (V.card:ℝ)≤2*(K:ℝ)*(J.card:ℝ) := by
    have hp:(0:ℝ)<p:=by exact_mod_cast (Fact.out:p.Prime).pos
    by_contra! bad
    have strict:=mul_lt_mul_of_pos_left bad hp
    nlinarith only [strict,left,scale]
  refine ⟨a,J,cover,fun j hj=>(mem_filter.mp hj).2,?_⟩
  rintro ⟨i,u⟩ ⟨j,v⟩ he
  change a+q*((i.val*K+u.val:ℕ):ZMod p)=a+q*((j.val*K+v.val:ℕ):ZMod p) at he
  have cancel:=mul_left_cancel₀ nonzero (add_left_cancel he)
  have below (j:Fin (p/K)) (v:Fin K) : j.val*K+v.val<p := by
    calc
      _ < (j.val+1)*K := by rw [Nat.succ_mul];exact Nat.add_lt_add_left v.isLt _
      _ ≤ (p/K)*K := Nat.mul_le_mul_right K j.isLt
      _ ≤ _ := Nat.div_mul_le_self p K
  have indices:=congrArg ZMod.val cancel
  rw [ZMod.val_natCast_of_lt (below i u),ZMod.val_natCast_of_lt (below j v)] at indices
  obtain ⟨sameJ,sameU⟩:=short_grid_index_unique K i.val j.val u.val v.val u.isLt v.isLt indices
  exact Prod.ext (Fin.ext sameJ) (Fin.ext sameU)

end E138Regularity.Higher
