import RamseyGridBinomial
import ErdosGridLabelBudget
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace Erdos77Rules

open Filter
open scoped Topology

def pairCountBudget (k : ℕ) :=(k+rootWidth k-2).choose (rootWidth k-1)+(rootWidth k-1)*rootWidth k

theorem labelBudget_le_pairCount {k : ℕ} (kp : 1≤k) :
    labelBudget k (rootWidth k)≤pairCountBudget k :=by
  exact Nat.add_le_add_right (classicalRamsey_choose_sub (by unfold rootWidth;omega) kp) _

theorem pairCount_le_envelope {k : ℕ} (kp : 1≤k) : pairCountBudget k≤labelEnvelope k :=by
  let r:=rootWidth k
  let b:=k+r
  have rr : 2*k≤r*r:=rootWidth_room k
  have r2 : 2≤r:=by
    by_contra! no
    have m : r≤1:=by omega
    have h:=Nat.mul_le_mul m m
    omega
  have bp : 0<b:=by dsimp only [b];omega
  have fit : (b-2).choose (r-1)≤b^r :=
    (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (Nat.sub_le _ _) _).trans
      (Nat.pow_le_pow_right bp (Nat.sub_le _ _)))
  have rb : r≤b:=by dsimp only [b];omega
  have extra : (r-1)*r≤b^r:=by
    calc _ ≤ b*b :=Nat.mul_le_mul ((Nat.sub_le r 1).trans rb) rb
         _ = b^2 :=(pow_two _).symm
         _ ≤ _ :=Nat.pow_le_pow_right bp r2
  change (b-2).choose (r-1)+(r-1)*r≤2*b^r
  omega

/-- Two critical-seed-sized graphs and a successful doubling rule using
q labels on each factor. Full labels on all grid vertices are outside this definition. -/
def endpointAvoider (k n q : ℕ) : Prop :=
  0<q ∧ ∃G H : SimpleGraph (Fin n),
    G.CliqueFree k ∧ Gᶜ.CliqueFree k ∧ H.CliqueFree k ∧ Hᶜ.CliqueFree k ∧
    ∃ (v w : Fin n→Fin q) (f : Fin q→Fin q→Fin q→Fin q→Bool→Bool→Bool),
      ∀c,¬∃e : Fin (2*k)↪Fin n×Fin n,mono
        (labeledGrid (colorOf G) (colorOf H) v w f) c e

theorem endpointAvoider_bound {k n q : ℕ} (kp : 1≤k) (witness : endpointAvoider k n q) :
    n<q*pairCountBudget k :=by
  obtain ⟨qp,G,H,gr,gb,hr,hb,v,w,f,avoids⟩:=witness
  have result:=labels_necessary G H k q n kp qp (by simp) (by simp) gr gb hr hb v w f avoids
  exact result.trans_le (Nat.mul_le_mul_left q (labelBudget_le_pairCount kp))

theorem critical_label_loss {q : ℕ→ℕ}
    (success : ∀ᶠ k : ℕ in atTop,endpointAvoider k (SimpleGraph.diagonalRamsey k-1) (q k))
    (used : ∀ᶠ k : ℕ in atTop,q k≤SimpleGraph.diagonalRamsey k-1) :
    Tendsto (fun k : ℕ=>((SimpleGraph.diagonalRamsey k:ℝ)/(q k:ℝ))^(1/(k:ℝ))) atTop (𝓝 1) :=by
  have tiny : Tendsto (fun k : ℕ=>(2:ℝ)^(1/(k:ℝ))) atTop (𝓝 1):=by
    simpa only [Real.rpow_zero] using
      (tendsto_const_nhds (x:=(2:ℝ))).rpow tendsto_one_div_atTop_nhds_zero_nat (Or.inl (by norm_num))
  have hi : Tendsto (fun k : ℕ=>(2:ℝ)^(1/(k:ℝ))*(labelEnvelope k:ℝ)^(1/(k:ℝ))) atTop (𝓝 1):=by
    simpa only [one_mul] using tiny.mul envelope_root_limit
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
  · filter_upwards [success,used] with k ok hq
    have qp : (0:ℝ)<q k:=by exact_mod_cast ok.1
    apply Real.one_le_rpow _ (by positivity)
    apply (one_le_div qp).2
    exact_mod_cast hq.trans (Nat.sub_le _ _)
  · filter_upwards [success,eventually_ge_atTop 2] with k ok large
    let R:=SimpleGraph.diagonalRamsey k
    have bound:=endpointAvoider_bound (by omega : 1≤k) ok
    have product : R-1≤q k*labelEnvelope k :=
      bound.le.trans (Nat.mul_le_mul_left _ (pairCount_le_envelope (by omega)))
    have Rp : 2≤R:=large.trans (Erdos77Bounds.le_diagonalRamsey k)
    have big : R≤q k*(2*labelEnvelope k) :=by
      have h:=Nat.mul_le_mul_left 2 product
      nlinarith only [h,show R≤2*(R-1) by omega]
    have qp : (0:ℝ)<q k:=by exact_mod_cast ok.1
    have ratio : (R:ℝ)/(q k:ℝ)≤2*(labelEnvelope k:ℝ) :=by
      apply (div_le_iff₀ qp).2
      exact_mod_cast big.trans_eq (Nat.mul_comm _ _)
    rw [←Real.mul_rpow (by norm_num) (Nat.cast_nonneg (labelEnvelope k))]
    exact Real.rpow_le_rpow (by positivity) ratio (by positivity)

/-- If such a labeled construction works eventually and q counts used
labels, its label sequence has exactly the same possible exponential
limit as the original Ramsey sequence. -/
theorem ramsey_subsequence_iff_label_limit (q φ : ℕ→ℕ) (L : ℝ) (flow : Tendsto φ atTop atTop)
    (success : ∀ᶠ k : ℕ in atTop,endpointAvoider k (SimpleGraph.diagonalRamsey k-1) (q k))
    (used : ∀ᶠ k : ℕ in atTop,q k≤SimpleGraph.diagonalRamsey k-1) :
    Tendsto (fun n=>Erdos77Bounds.normalizedRamseyRoot (φ n)) atTop (𝓝 L) ↔
    Tendsto (fun n=>(q (φ n):ℝ)^(1/(φ n:ℝ))) atTop (𝓝 L) :=by
  have rate:=(critical_label_loss success used).comp flow
  constructor
  · intro h
    have p:=h.div rate (by norm_num : (1:ℝ)≠0)
    rw [div_one] at p
    apply p.congr'
    filter_upwards [flow.eventually success,flow.eventually (eventually_ge_atTop 2)] with n ok large
    let k:=φ n
    change 2≤k at large
    have qp : (0:ℝ)<q k:=by exact_mod_cast ok.1
    have rp : (0:ℝ)<SimpleGraph.diagonalRamsey k:=by
      exact_mod_cast (show 0<SimpleGraph.diagonalRamsey k by have h0:=Erdos77Bounds.le_diagonalRamsey k;omega)
    have qr:=Real.rpow_pos_of_pos qp (1/(k:ℝ))
    have rr:=Real.rpow_pos_of_pos rp (1/(k:ℝ))
    change (SimpleGraph.diagonalRamsey k:ℝ)^(1/(k:ℝ)) /
      (((SimpleGraph.diagonalRamsey k:ℝ)/(q k:ℝ))^(1/(k:ℝ)))=(q k:ℝ)^(1/(k:ℝ))
    rw [Real.div_rpow rp.le qp.le]
    field_simp [rr.ne',qr.ne']
  · intro h
    have p:=rate.mul h
    rw [one_mul] at p
    apply p.congr'
    filter_upwards [flow.eventually success] with n ok
    let k:=φ n
    have qp : (0:ℝ)<q k:=by exact_mod_cast ok.1
    change ((SimpleGraph.diagonalRamsey k:ℝ)/(q k:ℝ))^(1/(k:ℝ))*(q k:ℝ)^(1/(k:ℝ))=
      (SimpleGraph.diagonalRamsey k:ℝ)^(1/(k:ℝ))
    rw [Real.div_rpow (Nat.cast_nonneg _) qp.le,div_mul_cancel₀ _ (Real.rpow_pos_of_pos qp _).ne']

theorem ramsey_limit_iff_label_limit (q : ℕ→ℕ) (L : ℝ)
    (success : ∀ᶠ k : ℕ in atTop,endpointAvoider k (SimpleGraph.diagonalRamsey k-1) (q k))
    (used : ∀ᶠ k : ℕ in atTop,q k≤SimpleGraph.diagonalRamsey k-1) :
    Tendsto Erdos77Bounds.normalizedRamseyRoot atTop (𝓝 L) ↔
    Tendsto (fun k : ℕ=>(q k:ℝ)^(1/(k:ℝ))) atTop (𝓝 L) :=
  ramsey_subsequence_iff_label_limit q id L tendsto_id success used

end Erdos77Rules

#print axioms Erdos77Rules.labelBudget_le_pairCount
#print axioms Erdos77Rules.pairCount_le_envelope
#print axioms Erdos77Rules.endpointAvoider_bound
#print axioms Erdos77Rules.critical_label_loss
#print axioms Erdos77Rules.ramsey_limit_iff_label_limit
#print axioms Erdos77Rules.ramsey_subsequence_iff_label_limit
