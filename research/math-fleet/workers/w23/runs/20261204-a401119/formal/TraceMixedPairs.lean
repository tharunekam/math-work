import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.BinaryPairBound
import FleetResearch.W23.A401119.MinusNihoTrace
import FleetResearch.W23.A401119.TraceOneCoord
import Mathlib

namespace MathFleet.W23.A401119

theorem fixed_trace_one_pair_disjoint {K : Type*} [Field K] [CharP K 2] {m : ℕ}
    {x y : K} (hx : x^(2^m)=x) (hy : y^(2^m)=y+1) : x≠y ∧ x≠y+1 := by
  have hne : y≠y+1 := by
    intro e
    exact zero_ne_one (add_left_cancel (show y+0=y+1 by rw [add_zero]; exact e))
  constructor
  · intro e
    rw [e,hy] at hx
    exact hne hx.symm
  · intro e
    have hy' : (y+1)^(2^m)=y := by
      rw [add_pow_char_pow,one_pow,hy,CharTwo.add_cancel_right]
    rw [e,hy'] at hx
    exact hne hx

/-- The exact mixed-pair lower bound underlying the computational trace-one slice.
A base inverse pair and two distinct same-output circle coordinates already give
six full-field inputs; two base pairs at output one need just one circle pair. -/
theorem mixed_base_circle_pair_bound {n m t k l : ℕ} (hm : 2≤m) (ht : 0 < t)
    (base : Fin k → GaloisField 2 n) (w : Fin l → GaloisField 2 n) (b : GaloisField 2 n)
    (hfix : ∀ i, (base i)^(2^m)=base i)
    (hbase : ∀ i j, base i=base j ∨ base i=base j+1 → i=j)
    (hcircle : ∀ i, (w i)^(2^m+1)=1) (hne : ∀ i, w i≠1)
    (hinj : Function.Injective (fun i => normOneCoord (w i)))
    (hb : ∀ i, (base i)⁻¹+(base i+1)⁻¹=b)
    (hc : ∀ i, (w i+(w i)⁻¹)*((w i)^(2*t+1)+((w i)^(2*t+1))⁻¹)=b) :
    2*(k+l) ≤ OMA.S_oeis_a401119.diffUnif n (minusNihoExponent m t) := by
  let f : Fin k ⊕ Fin l → GaloisField 2 n := Sum.elim base (fun i => normOneLift (w i))
  have tr (i : Fin l) : (normOneLift (w i))^(2^m)=normOneLift (w i)+1 :=
    (normOneLift_trace_and_ratio (hcircle i) (hne i)).1
  have bs (i : Fin k) : (base i+1)^(2^m)=base i+1 := by rw [add_pow_char_pow,one_pow,hfix]
  have sep : ∀ i j, f i=f j ∨ f i=f j+1 → i=j := by
    intro i j e
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (hbase i j e)
      | inr j =>
        obtain ⟨h0,h1⟩ := fixed_trace_one_pair_disjoint (hfix i) (tr j)
        rcases e with e|e
        · exact False.elim (h0 e)
        · exact False.elim (h1 e)
    | inr i =>
      cases j with
      | inl j =>
        rcases e with e|e
        · exact False.elim ((fixed_trace_one_pair_disjoint (hfix j) (tr i)).1 e.symm)
        · exact False.elim ((fixed_trace_one_pair_disjoint (bs j) (tr i)).1 e.symm)
      | inr j =>
        have he := (normOneLift_pair_iff (normOneCircle_ne_zero (hcircle j)) (hne j)).mp e
        apply congrArg Sum.inr
        apply hinj
        rcases he with he|he
        · exact congrArg normOneCoord he
        · exact (congrArg normOneCoord he).trans (normOneCoord_inv (w j))
  have hout : ∀ i, (f i+1)^(minusNihoExponent m t)+(f i)^(minusNihoExponent m t)=b := by
    intro i
    cases i with
    | inl i =>
      change (base i+1)^minusNihoExponent m t+(base i)^minusNihoExponent m t=b
      rw [minus_niho_on_subfield hm ht _ (bs i),minus_niho_on_subfield hm ht _ (hfix i),add_comm,hb]
    | inr i =>
      have hw:=normOneLift_trace_and_ratio (hcircle i) (hne i)
      exact (trace_one_minus_niho_derivative (by omega) ht _ _ hw.1 hw.2).trans (hc i)
  simpa only [Fintype.card_sum,Fintype.card_fin] using
    twice_index_card_le_diffUnif f b sep hout

end MathFleet.W23.A401119
