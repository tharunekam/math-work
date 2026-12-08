import SignalToPhysicalEndpointBox
import FourFaceCutBound

namespace E138Regularity.Higher
open Finset Complex Polynomial OMA.PhysicalPolarization
open scoped BigOperators ComplexConjugate

theorem orientVertex_norm {m:ℕ} (v:Fin m→Bool) (z:ℂ) : ‖orientVertex v z‖=‖z‖ := by
  have all (j:ℕ) : ‖((fun z:ℂ=>conj z)^[j]) z‖=‖z‖ := by
    induction j with
    | zero => rfl
    | succ j ih => simp only [Function.iterate_succ_apply',Complex.norm_conj,ih]
  exact all _

private theorem true_vertex_unit {p n:ℕ} [Fact p.Prime] {I:Type*}
    (P:Finset (Option (Fin n))→(ZMod p)[X]) (f:ZMod p→ℝ) (hf:∀ x,|f x|≤1)
    (χ:AddChar (ZMod p) ℂ) (q t:ZMod p) (b:Fin n→ZMod p) (sample:I→ZMod p)
    (v:Fin (n+1)→Bool) (s:Fin (n+1)→I) : ‖localizedTwist P f χ q t b sample v s‖≤1 := by
  unfold localizedTwist
  dsimp only
  rw [orientVertex_norm,norm_mul,Complex.norm_real,Real.norm_eq_abs,χ.norm_apply,mul_one]
  exact hf _

/-- A single actual vertex label, chosen independently of the physical
translation and every endpoint sample, retains a positive density of
genuinely high-scoring translated windows. -/
theorem frequent_fixed_diagonal {T X:Type*} [Fintype T] [Nonempty T] [Fintype X] [Nonempty X]
    {n:ℕ} (F:T→(Fin (n+1)→Bool)→(Fin (n+1)→X)→ℂ)
    (bounded:∀ t v z,‖F t v z‖≤1) {γ:ℝ} (pos:0≤γ)
    (mean:γ≤(𝔼 t:T,endpointBoxAverage (F t)).re) :
    ∃ (v:Fin (n+1)→Bool) (V:Finset T),
      γ*(Fintype.card T:ℝ)≤2*(2:ℝ)^(n+1)*(V.card:ℝ) ∧
      ∀ t∈V,γ/2≤‖endpointBoxAverage (fun _ : Fin (n+1)→Bool=>F t v)‖ := by
  classical
  let A:Finset T:=univ.filter (fun t=>γ/2≤‖endpointBoxAverage (F t)‖)
  have mem (t:T):t∈A ↔ γ/2≤‖endpointBoxAverage (F t)‖ := by simp [A]
  have cap (t:T) : (endpointBoxAverage (F t)).re≤γ/2+(if t∈A then (1:ℝ) else 0) := by
    have le:=(endpointBoxAverage (F t)).re_le_norm
    by_cases ht:t∈A
    · have unit:=bounded_endpoint_average (F t) (bounded t)
      rw [if_pos ht]
      linarith
    · rw [if_neg ht,add_zero]
      exact le.trans (lt_of_not_ge (fun h=>ht ((mem t).2 h))).le
  have av:=expect_le_expect (s:=univ) (fun t _=>cap t)
  rw [expect_add_distrib,Fintype.expect_const] at av
  rw [Complex.re_expect] at mean
  have marked : γ/2≤𝔼 t:T,if t∈A then (1:ℝ) else 0 := by linarith
  rw [Fintype.expect_eq_sum_div_card] at marked
  have card : γ/2*(Fintype.card T:ℝ)≤(A.card:ℝ) := by
    apply (le_div_iff₀ (by exact_mod_cast (Fintype.card_pos:0<Fintype.card T))).mp
    simpa [Finset.sum_boole] using marked
  choose pick good using fun t=>box_single_diagonal (F t)
  let V (v:Fin (n+1)→Bool):=A.filter (fun t=>pick t=v)
  obtain ⟨v,_,maximal⟩:=exists_max_image (univ:Finset (Fin (n+1)→Bool))
    (fun v=>(V v).card) univ_nonempty
  have split : (∑v,(V v).card)=A.card := by
    calc
      _ = ∑ v,∑ t∈A,if pick t=v then (1:ℕ) else 0 := by simp [V,sum_boole]
      _ = ∑ t∈A,∑ v,if pick t=v then (1:ℕ) else 0 := sum_comm
      _ = _ := by simp
  have maxsum: A.card≤2^(n+1)*(V v).card := by
    rw [←split]
    calc
      _ ≤ ∑ _u:Fin (n+1)→Bool,(V v).card := sum_le_sum fun u hu=>maximal u hu
      _ = _ := by simp
  have scale : (A.card:ℝ)≤(2:ℝ)^(n+1)*(V v).card := by exact_mod_cast maxsum
  refine ⟨v,V v,by linarith only [card,scale],?_⟩
  intro t ht
  obtain ⟨ha,eq⟩:=mem_filter.mp ht
  exact ((mem t).mp ha).trans (eq ▸ good t)

/-- Positive original Fourier energy gives many genuine translated
diagonal boxes of one fixed original modulated signal in every degree. -/
theorem original_frequent_diagonal {p n L:ℕ} [Fact p.Prime] (size:n+1<p) (side:0<L)
    (c:Finset (Fin n)→ZMod p) (f:ZMod p→ℝ) (hf:∀ x,|f x|≤1) (χ:AddChar (ZMod p) ℂ)
    (b:Fin n→ZMod p) (q:ZMod p) {β:ℝ} (positive:0≤β)
    (signal:β≤𝔼 j:Fin n→Fin L,
      let h (i:Fin n):=b i+q*((j i).val:ZMod p)
      Complex.normSq (𝔼 x:ZMod p,frequencyIntegrand f (physicalFrequency c h) χ h x)) :
    ∃ (P:Finset (Option (Fin n))→(ZMod p)[X]) (v:Fin (n+1)→Bool) (V:Finset (ZMod p)),
      (∀ U,(P U).natDegree≤n+1) ∧
      (β/(4:ℝ)^n)*(p:ℝ)≤2*(2:ℝ)^(n+1)*(V.card:ℝ) ∧
      ∀ t∈V,(β/(4:ℝ)^n)/2≤‖endpointBoxAverage (fun _ : Fin (n+1)→Bool=>
        localizedTwist P f χ q t b (fun j:Fin (2*L)=>(j.val:ZMod p)) v)‖ := by
  letI : NeZero (2*L):=⟨by omega⟩
  obtain ⟨P,degree,avg⟩:=signal_to_physical_box size side c f χ b q signal
  let F:=fun t=>localizedTwist P f χ q t b (fun j:Fin (2*L)=>(j.val:ZMod p))
  have mean : β/(4:ℝ)^n≤(𝔼 t:ZMod p,endpointBoxAverage (F t)).re := by
    apply (div_le_iff₀ (by positivity)).mpr
    simpa only [mul_comm ((4:ℝ)^n)] using avg
  obtain ⟨v,V,card,high⟩:=frequent_fixed_diagonal F
    (fun t v z=>true_vertex_unit P f hf χ q t b _ v z) (div_nonneg positive (by positivity)) mean
  exact ⟨P,v,V,degree,by simpa only [ZMod.card] using card,high⟩

end E138Regularity.Higher
