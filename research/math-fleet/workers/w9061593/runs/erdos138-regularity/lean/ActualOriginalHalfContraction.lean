import OriginalNetworkElimination

open scoped BigOperators
open Finset Classical

set_option maxHeartbeats 2500000

namespace E138Regularity.PhysicalProbeSampling

abbrev OriginalHalfSite (n : ℕ) := Sum Bool (Fin n × Bool)

/-- The side of a physical correlation, before a single hidden matching or
independent summand has been integrated out. -/
noncomputable def markedHalfIntegrand {V : Type*} [AddCommGroup V] {n : ℕ}
    (target : V → ℂ) (left right : Fin n → V → ℂ) (w : Fin n → V) (gate : V → ℂ)
    (c : OriginalHalfSite n → V) : ℂ :=
  let v := c (Sum.inl false)
  let d := c (Sum.inl true)
  target v*target d*(if v=d then (1:ℂ) else 0)*
    ((∏ j : Fin n,
      let l := c (Sum.inr (j,false))
      let r := c (Sum.inr (j,true))
      left j l*right j r*(if l+r=w j+v then (1:ℂ) else 0))*gate v)

/-- Evaluation with the target squared and each original pair-sum collapsed. -/
noncomputable def exactHalfEvaluation {V : Type*} [Fintype V] [AddCommGroup V] {n : ℕ}
    (target : V → ℂ) (left right : Fin n → V → ℂ) (w : Fin n → V) (gate : V → ℂ) : ℂ :=
  ∑ v : V, (target v)^2*((∏ j : Fin n, ∑ l : V, left j l*right j (w j+v-l))*gate v)

theorem evaluate_original_half_network {V : Type*} [Fintype V] [AddCommGroup V] {n : ℕ}
    (target : V → ℂ) (left right : Fin n → V → ℂ) (w : Fin n → V) (gate : V → ℂ) :
    (∑ c : OriginalHalfSite n → V, markedHalfIntegrand target left right w gate c)=
      exactHalfEvaluation target left right w gate := by
  classical
  let A (d : Bool → V) := target (d false)*target (d true)*(if d false=d true then (1:ℂ) else 0)
  let P (v : V) (j : Fin n) (c : Bool → V) :=
    left j (c false)*right j (c true)*(if c false+c true=w j+v then (1:ℂ) else 0)
  let Q (v : V) := ∏ j : Fin n, ∑ l : V, left j l*right j (w j+v-l)
  have prod (v : V) :
      (∑ r : Fin n × Bool → V, ∏ j : Fin n, P v j (fun k => r (j,k)))=Q v := by
    calc
      _ = ∑ r : Fin n → Bool → V, ∏ j : Fin n, P v j (r j) :=
        Fintype.sum_equiv (Equiv.curry (Fin n) Bool V) _ _ (fun _ => rfl)
      _ = ∏ j : Fin n, ∑ t : Bool → V, P v j t := by rw [Fintype.prod_sum]
      _ = _ := prod_congr rfl (fun j _ => contract_actual_pair_sum (left j) (right j) (w j+v))
  let f (d : Bool → V) (r : Fin n × Bool → V) :=
    A d*((∏ j : Fin n, P (d false) j (fun k => r (j,k)))*gate (d false))
  have half (d : Bool → V) : (∑ r : Fin n × Bool → V, f d r)=A d*(Q (d false)*gate (d false)) := by
    dsimp only [f]
    rw [←mul_sum,←sum_mul,prod]
  calc
    _ = ∑ z : (Bool → V) × (Fin n × Bool → V), f z.1 z.2 :=
      Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow Bool (Fin n × Bool) V) _ _ (fun _ => rfl)
    _ = ∑ d : Bool → V, ∑ r : Fin n × Bool → V, f d r := Fintype.sum_prod_type _
    _ = ∑ d : Bool → V, A d*(Q (d false)*gate (d false)) := sum_congr rfl (fun d _ => half d)
    _ = _ := contract_actual_duplicate target (fun v => Q v*gate v)

/-- Physical summand sampling on a single side commutes with integrating
the whole hidden output tuple. Each row is a normalized true convolution. -/
theorem average_original_half_network {V Z : Type*} [Fintype V] [AddCommGroup V] [Fintype Z]
    {n : ℕ} (target : V → ℂ) (left right : Fin n → Z → V → ℂ)
    (w : Fin n → V) (gate : V → ℂ) :
    (𝔼 q : Fin n → Z, exactHalfEvaluation target (fun j => left j (q j)) (fun j => right j (q j)) w gate)=
      ∑ v : V, (target v)^2*((∏ j : Fin n, 𝔼 y : Z, ∑ l : V, left j y l*right j y (w j+v-l))*gate v) := by
  classical
  unfold exactHalfEvaluation
  rw [expect_sum_comm]
  apply sum_congr rfl
  intro v _
  have independent (F : Fin n → Z → ℂ) :
      (𝔼 q : Fin n → Z, ∏ j : Fin n, F j (q j))=∏ j : Fin n, 𝔼 y : Z, F j y := by
    simp only [Fintype.expect_eq_sum_div_card,Fintype.card_fun,Finset.prod_div_distrib]
    rw [Fintype.prod_sum]
    simp
  rw [←mul_expect,←expect_mul,independent (fun j y => ∑ l : V, left j y l*right j y (w j+v-l))]

end E138Regularity.PhysicalProbeSampling
