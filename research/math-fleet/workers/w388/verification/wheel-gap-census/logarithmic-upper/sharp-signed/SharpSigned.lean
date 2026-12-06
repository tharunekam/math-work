import CoutFerme687

/-! Signed Jacobsthal intervals for the full variable-displacement stock.
The finite loss, sieve estimates, cutoff scales and exact reference constant are due to
François Brunel (native archive 12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2).
This companion propagates a free stock/band margin into the signed-modulus transport.
The local band equality and scale proofs are reused with credit from his
SurvieTotale687 and JacobsthalExtension687. -/

namespace W388SharpSigned
open Filter GainVariable687 Transfert687 SurvieTotale687 JacobsthalExtension687
open BorneProduit687 OAI.Erdos970 Erdos970Dependency.InvariantCostBound
open scoped Asymptotics Topology BigOperators

private theorem band_remaining {z x N : ℕ} (h : z ≤ x) (a : ℕ → ℕ) :
    remaining (survivors z N a) (x.primesLE \ z.primesLE) a = survivors x N a := by
  classical
  ext i
  simp only [remaining,survivors,Finset.mem_filter,Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨hi,old⟩,newer⟩
    refine ⟨hi,?_⟩
    intro p hp
    by_cases hm : p ∈ z.primesLE
    · exact old p hm
    · exact newer p ⟨hp,hm⟩
  · rintro ⟨hi,avoid⟩
    refine ⟨⟨hi,fun p hp => avoid p ?_⟩,fun p hp => avoid p hp.1⟩
    obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨le.trans h,prime⟩

theorem retained {c K d κ : ℝ} (hk : 1 < κ) (hK : 0 < K)
    (hd : 0 < d) (hh : d ≤ 1/2) (margin : κ*d*K < c)
    (hs : stockBound c d) (hP : progressionBound K d) :
    ∀ᶠ x : ℕ in atTop, ∀ (a : ℕ → ℕ) (E : Finset ℕ),
      (∀ p ∈ E, x < p ∧ p.Prime) → (E.card:ℝ) ≤ (x:ℝ)/Real.log x →
      ((c-κ*d*K)/2)*stockUnit d x ≤ ((remaining (survivors x (length d x) a) E a).card:ℝ) := by
  classical
  let m := c-κ*d*K
  have hm : 0 < m := sub_pos.mpr margin
  have tends : Tendsto (fun x : ℕ => Real.log (x:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hs,hP,CribleTransfert687.progression_at_reference hd hh,
    TransfertLimite687.sharp_band hk hd hh,tends.eventually_ge_atTop 4,
    (Real.tendsto_log_atTop.comp tends).eventually_ge_atTop (70/m),
    eventually_ge_atTop (1:ℕ)] with x hstock hband hlarge hmass hL hll hx
  intro a E hE size
  let L := Real.log (x:ℝ)
  let V := classUnit d x
  let W := stockUnit d x
  let z := ⌊top d x⌋₊
  let N := length d x
  let S := survivors z N a
  let T := survivors x N a
  let P := x.primesLE \ z.primesLE
  have xp : (0:ℝ) < x := by exact_mod_cast hx
  have Lp : 0 < L := by change 4 ≤ L at hL; linarith
  have LLp : 0 ≤ Real.log L := Real.log_nonneg (by change 4 ≤ L at hL; linarith)
  have Vn : 0 ≤ V := div_nonneg (Nat.cast_nonneg _) Lp.le
  have Wn : 0 ≤ W := mul_nonneg Vn (div_nonneg LLp Lp.le)
  have top_le : top d x ≤ (x:ℝ) := div_le_self xp.le (Real.one_le_rpow (by change 4 ≤ L at hL; linarith) hd.le)
  have zle : z ≤ x := Nat.floor_le_of_le top_le
  have incl : T ⊆ S := by
    intro n hn
    obtain ⟨hi,avoid⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_filter.mpr ⟨hi,fun p hp => avoid p ?_⟩
    obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨le.trans zle,prime⟩
  have loss1 : (∑ p ∈ P, (charge S a p:ℝ)) ≤ (κ*d*K)*W := calc
    _ ≤ ∑ p ∈ P, K*(V/p) := Finset.sum_le_sum (hband a)
    _ = (K*V)*(∑ p ∈ P, (1:ℝ)/p) := by simp only [Finset.mul_sum,mul_one_div,mul_div_assoc]
    _ ≤ (K*V)*(κ*d*Real.log L/L) := mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = _ := by dsimp [W,stockUnit,V,L]; ring
  have loss2 : (∑ p ∈ E, (charge T a p:ℝ)) ≤ (m/2)*W := calc
    _ ≤ ∑ _p ∈ E, 35*(V/x) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨gt,prime⟩ := hE p hp
      have mono : charge T a p ≤ charge S a p :=
        Finset.card_le_card (Finset.filter_subset_filter _ incl)
      exact (show (charge T a p:ℝ) ≤ charge S a p by exact_mod_cast mono).trans
        (hlarge a x p le_rfl top_le gt.le prime (zle.trans_lt gt))
    _ = (E.card:ℝ)*(35*(V/x)) := by simp
    _ ≤ ((x:ℝ)/L)*(35*(V/x)) := mul_le_mul_of_nonneg_right size (by positivity)
    _ = 35*(V/L) := by field_simp
    _ ≤ (m/2)*W := by
      have scale : 70 ≤ m*Real.log L := by
        change 70/m ≤ Real.log L at hll
        linarith [(div_le_iff₀ hm).1 hll]
      have aux := mul_le_mul_of_nonneg_right (show 35 ≤ m/2*Real.log L by linarith) (div_nonneg Vn Lp.le)
      calc
        _ ≤ (m/2*Real.log L)*(V/L) := aux
        _ = (m/2)*W := by change _ = (m/2)*(V*(Real.log L/L)); ring
  have f1 := finite_loss S P a
  change S.card ≤ (remaining (survivors z N a) (x.primesLE \ z.primesLE) a).card + _ at f1
  rw [band_remaining zle] at f1
  have b1 : (S.card:ℝ) ≤ T.card + ∑ p ∈ P, (charge S a p:ℝ) := by exact_mod_cast f1
  have b2 : (T.card:ℝ) ≤ (remaining T E a).card + ∑ p ∈ E, (charge T a p:ℝ) := by
    exact_mod_cast finite_loss T E a
  have start : c*W ≤ (S.card:ℝ) := hstock a
  change (m/2)*W ≤ ((remaining T E a).card:ℝ)
  dsimp only [m] at *
  linarith

theorem arbitrary {c K d κ : ℝ} (hk : 1 < κ) (hK : 0 < K)
    (hd : 0 < d) (hh : d ≤ 1/2) (margin : κ*d*K < c)
    (hs : stockBound c d) (hP : progressionBound K d) :
    ∀ᶠ x : ℕ in atTop, ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) →
      (P.card:ℝ) ≤ (x:ℝ)/Real.log x → ∀ a : ℕ → ℕ,
      ∃ i ∈ Finset.Icc 1 (length d x), ∀ p ∈ P, i%p ≠ a p%p := by
  have hc : 0 < (c-κ*d*K)/2 := div_pos (sub_pos.mpr margin) (by norm_num)
  have stock := retained hk hK hd hh margin hs hP
  filter_upwards [stock,stockUnit_pos hd hh] with x bound pos
  intro P primes size a
  let E := P \ x.primesLE
  have big : ∀ p ∈ E, x < p ∧ p.Prime := by
    intro p hp
    obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp hp
    exact ⟨lt_of_not_ge (fun h => out (Nat.mem_primesLE.mpr ⟨h,primes p mem⟩)),primes p mem⟩
  have small : (E.card:ℝ) ≤ P.card := by exact_mod_cast Finset.card_le_card (show E ⊆ P from Finset.sdiff_subset)
  have positive := (mul_pos hc pos).trans_le (bound a E big (small.trans size))
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by exact_mod_cast positive)
  obtain ⟨inside,extra⟩ := Finset.mem_filter.mp hi
  obtain ⟨interval,old⟩ := Finset.mem_filter.mp inside
  refine ⟨i,interval,?_⟩
  intro p hp
  by_cases h : p ∈ x.primesLE
  · exact old p h
  · exact extra p (Finset.mem_sdiff.mpr ⟨hp,h⟩)

private theorem scales :
    ∀ᶠ k : ℕ in atTop, 0 < Real.log k ∧ k ≤ cutoff k ∧
      (cutoff k:ℝ) ≤ 3*k*Real.log k ∧ (k:ℝ) ≤ (cutoff k:ℝ)/Real.log (cutoff k) := by
  have inc : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have small := Real.isLittleO_log_id_atTop.bound (show (0:ℝ) < 1/3 by norm_num)
  filter_upwards [inc.eventually small,(Real.tendsto_log_atTop.comp inc).eventually_ge_atTop 2,
    eventually_ge_atTop (2:ℕ)] with k hs hL hk
  let L := Real.log (k:ℝ)
  change 2 ≤ L at hL
  have kp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have lp : 0 < L := by linarith
  have hlk : L ≤ (1/3)*(k:ℝ) := by
    change ‖L‖ ≤ (1/3:ℝ)*‖(k:ℝ)‖ at hs
    simpa only [Real.norm_eq_abs,abs_of_nonneg lp.le,abs_of_nonneg kp.le] using hs
  have lo : 2*(k:ℝ)*L ≤ cutoff k := Nat.le_ceil _
  have up : (cutoff k:ℝ) ≤ 3*k*L := by
    have ceil_lt : (cutoff k:ℝ) < 2*k*L+1 := Nat.ceil_lt_add_one (by positivity)
    have kr : (2:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [mul_nonneg (sub_nonneg.mpr kr) (sub_nonneg.mpr hL)]
  have kx : k ≤ cutoff k := by
    exact_mod_cast (show (k:ℝ) ≤ cutoff k by nlinarith [mul_nonneg kp.le (sub_nonneg.mpr hL)])
  have xs : (cutoff k:ℝ) ≤ (k:ℝ)^2 := by
    nlinarith [mul_nonneg kp.le (show 0 ≤ (k:ℝ)-3*L by linarith)]
  have logp := Real.log_pos (show (1:ℝ) < cutoff k by exact_mod_cast (by omega : 1 < cutoff k))
  have xu : Real.log (cutoff k) ≤ 2*L := by
    have xpos : (0:ℝ) < cutoff k := kp.trans_le (by exact_mod_cast kx)
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log xpos xs
  refine ⟨lp,kx,up,(le_div_iff₀ logp).2 ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left xu kp.le]

private theorem evolves : Tendsto cutoff atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [scales,eventually_ge_atTop n] with k h hk
  exact hk.trans h.2.1

private theorem scale_bound {d : ℝ} (hd : 0 < d) :
    (fun k : ℕ => (cutoff k:ℝ)^2/(Real.log (cutoff k))^(2+2*d)) =O[atTop]
      (fun k : ℕ => (k:ℝ)^2/(Real.log k)^(2*d)) := by
  apply Asymptotics.IsBigO.of_bound 9
  filter_upwards [scales,eventually_ge_atTop (2:ℕ)] with k h hk
  obtain ⟨lp,kx,xup,_⟩ := h
  have kp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have logs := Real.log_le_log kp (show (k:ℝ) ≤ cutoff k by exact_mod_cast kx)
  have xp : 0 < Real.log (cutoff k) := lp.trans_le logs
  simp only [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ (cutoff k:ℝ)^2/(Real.log (cutoff k))^(2+2*d) by positivity),
    abs_of_nonneg (show 0 ≤ (k:ℝ)^2/(Real.log k)^(2*d) by positivity)]
  calc _ ≤ (3*k*Real.log k)^2/(Real.log k)^(2+2*d) := by gcongr
       _ = _ := by
         rw [Real.rpow_add lp,Real.rpow_two]
         field_simp
         ring

theorem from_margin {c K d κ : ℝ} (hk : 1 < κ) (hK : 0 < K)
    (hd : 0 < d) (hh : d ≤ 1/2) (margin : κ*d*K < c)
    (hs : stockBound c d) (hP : progressionBound K d) :
    (fun k : ℕ => (Erdos970.jacobsthalFunction k:ℝ)) =O[atTop]
      (fun k : ℕ => (k:ℝ)^2/(Real.log k)^(2*d)) := by
  have clean := arbitrary hk hK hd hh margin hs hP
  have len : (fun k : ℕ => (length d (cutoff k):ℝ)) =O[atTop]
      (fun k : ℕ => (cutoff k:ℝ)^2/(Real.log (cutoff k))^(2+2*d)) :=
    (block_scale hd hh).comp_tendsto evolves
  apply Asymptotics.IsBigO.trans _ (len.trans (scale_bound hd))
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [scales,evolves.eventually clean] with k h sieve
  have bound : Erdos970.IsJacobsthalBound k (length d (cutoff k)) := by
    apply interval_bound
    intro P primes count
    exact sieve P primes ((show (P.card:ℝ) ≤ k by exact_mod_cast count).trans h.2.2.2)
  have endpt : Erdos970.jacobsthalFunction k ≤ length d (cutoff k) := Nat.sInf_le bound
  simpa using (show (Erdos970.jacobsthalFunction k:ℝ) ≤ (length d (cutoff k):ℝ) by exact_mod_cast endpt)

theorem signed_of_lt {s : ℝ} (hs : 0 < s) (h1 : s ≤ 1) (below : s < SurplusLibre687.limit) :
    (fun k : ℕ => (Erdos970.jacobsthalFunction k:ℝ)) =O[atTop]
      (fun k : ℕ => (k:ℝ)^2/(Real.log k)^s) := by
  obtain ⟨b,sb,br⟩ := exists_between below
  have bp := hs.trans sb
  let gap := fun e : ℝ => (1-e)^3*b - (1+e)*(s/2)*((2+e)*(1+e)/(1-e))
  have continuous : ContinuousAt gap 0 := by
    dsimp [gap]
    fun_prop (disch := norm_num)
  have gpos : 0 < gap 0 := by dsimp [gap]; linarith
  have eventual : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), e < 1 ∧ 0 < gap e :=
    ((eventually_lt_nhds (by norm_num : (0:ℝ) < 1)).and
      (continuous.tendsto.eventually (Ioi_mem_nhds gpos))).filter_mono nhdsWithin_le_nhds
  have right : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
  obtain ⟨e, ep, eu, good⟩ := (right.and eventual).exists
  change 0 < e at ep
  change 0 < (1-e)^3*b - (1+e)*(s/2)*((2+e)*(1+e)/(1-e)) at good
  have er : 0 < 1-e := by linarith
  have ht := from_margin (κ := 1+e) (d := s/2)
    (by linarith) (show 0 < (2+e)*(1+e)/(1-e) by positivity)
    (by linarith) (by linarith) (sub_pos.mp good)
    (StockAsymptotique687.stock bp er (by linarith)
      (SurplusLibre687.source_of_lt bp br) (by linarith) (by linarith))
    (ProgressionParametree687.uniform_progression_with (θ := e) (η := e)
      ep eu ep (by linarith) (by linarith))
  simpa only [show 2*(s/2)=s by ring] using ht

theorem signed_upper {s : ℝ} (hp : 0 < s) (hs : s ≤ 1)
    (h : s < 2*(47/24-3*Real.log 2+(Real.log 2)^2)/
      (4*(Real.exp Real.eulerMascheroniConstant)^2-4*Real.exp Real.eulerMascheroniConstant-1)) :
    (fun k : ℕ => (Erdos970.jacobsthalFunction k:ℝ)) =O[atTop]
      (fun k : ℕ => (k:ℝ)^2/(Real.log k)^s) := by
  apply signed_of_lt hp hs
  simpa only [SurplusLibre687.limit,CoefficientExact687.coefficient,CoutFerme687.cost] using h

#print axioms retained
#print axioms arbitrary
#print axioms from_margin
#print axioms signed_of_lt
#print axioms signed_upper
end W388SharpSigned
