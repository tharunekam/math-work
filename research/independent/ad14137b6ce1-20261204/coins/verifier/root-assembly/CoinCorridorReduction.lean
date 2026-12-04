import GuardedCoinBridge
import OneSidedMasks
import CoinRootReduction
import CorridorBinArithmetic

/-! Conditional original-root assembly and weighted endpoint support. Full corridor certificates remain required. -/

/- Source section: SignedCoinContradiction.lean -/

namespace IndependentCoins489584.RootAssembly

open OMA.S_mo_489584 OMA.CoinMaximum489584
open IndependentCoins489584.Corridor IndependentCoins489584.OneSided

/-- Bind the checked all-word signed masks to genuine shortest coin anchors.
    The local guarded corridors are the sole remaining obstruction premise. -/
theorem no_departure_of_guarded_corridors {S : Set ℕ}
    (hpos : ∀ a∈S, 0<a)
    (hgap : ∀ D : ℕ, ∃ a∈S, ∀ c∈S, a<c → a+D<c) (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (k A r u : ℕ) (hA : A∈S) (hlo : 2^k<A) (hhi : A<2^(k+1))
    (hpows : ∀ e≤k, 2^e∈S) (hodd : u%2=1) (hAeq : A=2^k+u*2^r)
    (hcorridor : GuardedCorridors R k A) : False := by
  classical
  have hupos : 0<u := by omega
  have hsmall : u*2^r<2^k := by
    rw [pow_succ'] at hhi
    omega
  let merged : Bool := decide (2^k≤2*(u*2^r) ∧ 2^(k+1)∈S)
  obtain ⟨sm⟩ := signed_masks_exist merged u hodd
  let d := r+sm.width
  have hwidth := signed_width_scale k r u sm.width hupos hsmall sm.leading sm.upper
  have hd : d≤k := by dsimp [d]; omega
  have htopDown : (2:ℕ)^d≤2*(u*2^r) := by
    dsimp [d]
    rw [pow_add]
    calc
      2^r*2^sm.width≤2^r*(2*u) := Nat.mul_le_mul_left _ sm.leading
      _=2*(u*2^r) := by ring
  have hm : merged=true → d=k ∧ 2^(k+1)∈S := by
    intro he
    have hp : 2^k≤2*(u*2^r) ∧ 2^(k+1)∈S := by simpa [merged] using he
    exact ⟨by dsimp [d]; have ht := hwidth.2 hp.1; omega, hp.2⟩
  have hm' : merged=false → d=k → 2^(k+1)∉S := by
    intro he hdk hcoin
    have hn : ¬ (2^k≤2*(u*2^r) ∧ 2^(k+1)∈S) := by simpa [merged] using he
    exact hn ⟨by simpa only [hdk] using htopDown, hcoin⟩
  have hNoLow := no_low_three hpos hgap hu R hR
  obtain ⟨U, hU, hUcard, hUsum, hUlower, hUshape⟩ :=
    positive_signed_anchor hu R hR k d hd merged sm.terminal hpows hNoLow hm hm'
  let P := sm.plus.map (fun e => r+e)
  let N := sm.minus.map (fun e => r+e)
  let MP := U+digitMask P
  let MN := ({A} : Multiset ℕ)+digitMask N
  have hQ : 0<(2:ℕ)^r := by positivity
  have hAN : A=2^k+2^r*u := by simpa only [Nat.mul_comm u (2^r)] using hAeq
  have hAShort : IsShortest S ({A} : Multiset ℕ).sum {A} := by
    simpa using singleton_shortest hA (hpos A hA)
  have hsmallMask (xs : List ℕ) (hfit : ∀ e∈xs, e<sm.width) :
      ∀ a∈digitMask (xs.map (fun e => r+e)), a<2^d := by
    intro a ha
    obtain ⟨e, he, hae⟩ := mem_digitMask.mp ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    rw [hae]
    apply Nat.pow_lt_pow_right (by decide)
    dsimp [d]
    exact Nat.add_lt_add_left (hfit j hj) r
  have hmaskRep (xs : List ℕ) (hfit : ∀ e∈xs, e<sm.width) :
      ∀ a∈digitMask (xs.map (fun e => r+e)), a∈S := by
    intro a ha
    obtain ⟨e, he, hae⟩ := mem_digitMask.mp ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    rw [hae]
    apply hpows
    have ht := hfit j hj
    dsimp [d] at hd
    omega
  have habsP : ∀ e∈P, 2^e∉U := by
    intro e he hmem
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    have ht : (2:ℕ)^(r+j)<2^d := by
      apply Nat.pow_lt_pow_right (by decide)
      dsimp [d]
      exact Nat.add_lt_add_left (sm.plusFits j hj) r
    have ht' := hUlower _ hmem
    omega
  have hDB : (2:ℕ)^d≤2^k := Nat.pow_le_pow_right (by decide) hd
  have habsN : ∀ e∈N, 2^e∉({A} : Multiset ℕ) := by
    intro e he hmem
    have hae : 2^e=A := by simpa using hmem
    have hs : 2^e<2^d := hsmallMask sm.minus sm.minusFits _
      (mem_digitMask.mpr ⟨e,he,rfl⟩)
    omega
  have hPrep : IsRep S MP.sum MP := by
    constructor
    · intro a ha
      rcases Multiset.mem_add.mp ha with ha | ha
      · exact hU.1.1 a ha
      · exact hmaskRep sm.plus sm.plusFits a ha
    · rfl
  have hNrep : IsRep S MN.sum MN := by
    constructor
    · intro a ha
      rcases Multiset.mem_add.mp ha with ha | ha
      · exact hAShort.1.1 a ha
      · exact hmaskRep sm.minus sm.minusFits a ha
    · rfl
  have hPsum : MP.sum=2^k+bitNat sm.terminal*2^d+2^r*maskValue sm.plus := by
    simp only [MP,P,Multiset.sum_add,scaled_digitMask_sum,hUsum,maskValue]
  have hNsum : MN.sum=A+2^r*maskValue sm.minus := by
    simp only [MN,N,Multiset.sum_add,Multiset.sum_singleton,scaled_digitMask_sum,maskValue]
  have htopEq : 2^r*topValue sm.terminal sm.width=bitNat sm.terminal*2^d := by
    simp only [topValue,d,pow_add]
    ring
  have hvalue := congrArg (fun x : ℕ => 2^r*x) sm.exactValue
  rw [mul_add,mul_add,htopEq] at hvalue
  have hsame : MP.sum=MN.sum := by omega
  have hroomN : MN.sum+2^k<2*A := by
    have ht := Nat.mul_lt_mul_of_pos_left sm.room hQ
    omega
  have hroomP : MP.sum+2^k<2*A := by omega
  have hPcard : MP.card=1+ordinaryCost merged false sm.terminal sm.plus sm.minus := by
    simp [MP,P,ordinaryCost,hUcard,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  have hNcard : MN.card=1+ordinaryCost merged true sm.terminal sm.plus sm.minus := by
    simp [MN,N,ordinaryCost,Nat.add_comm]
  have hAin : A∈MN := Multiset.mem_add.mpr (Or.inl (by simp))
  have hAnotin : A∉MP := by
    intro ha
    rcases Multiset.mem_add.mp ha with ha | ha
    · rcases hUshape A ha with ht | ht
      · omega
      · omega
    · have ht := hsmallMask sm.plus sm.plusFits A ha
      omega
  have hne : MN≠MP := by
    intro he
    apply hAnotin
    simpa only [←he] using hAin
  have hgP (ho : sm.protectNeg=false) :
      ∀ pre e post, P=pre++e::post → e+requiredDepth (U.card+pre.length)≤k := by
    intro pre e post hs
    obtain ⟨j,hj,hej,hcount⟩ := scaled_prefix_count sm.plus pre post r e sm.plusDescending hs
    have hjw := sm.plusFits j hj
    have hg := sm.guards j hjw
    rw [ho] at hg
    change requiredDepth ((sm.plus.filter (fun f => decide (j≤f))).length+
      topPrice merged sm.terminal) ≤ sm.width-j at hg
    have hlen : (sm.plus.filter (fun f => decide (j≤f))).length+topPrice merged sm.terminal=
        U.card+pre.length := by omega
    rw [hlen] at hg
    dsimp [d] at hd
    omega
  have hgN (ho : sm.protectNeg=true) :
      ∀ pre e post, N=pre++e::post → e+requiredDepth (({A}:Multiset ℕ).card+pre.length)≤k := by
    intro pre e post hs
    obtain ⟨j,hj,hej,hcount⟩ := scaled_prefix_count sm.minus pre post r e sm.minusDescending hs
    have hjw := sm.minusFits j hj
    have hg := sm.guards j hjw
    rw [ho] at hg
    change requiredDepth ((sm.minus.filter (fun f => decide (j≤f))).length) ≤ sm.width-j at hg
    rw [hcount] at hg
    simp only [Multiset.card_singleton]
    dsimp [d] at hd
    have hcardEq : 1+pre.length=pre.length+1 := Nat.add_comm _ _
    rw [hcardEq]
    omega
  have hlong := sm.atLeastAsLong
  cases ho : sm.protectNeg with
  | false =>
    simp only [ho,Bool.not_false] at hlong
    apply contradiction_of_guarded_comparison hu R hR k A hcorridor hpows U P
      hU (by omega) (by omega) (scaled_descending sm.plus r sm.plusDescending) habsP
      hroomP (hgP ho) MN
    · change IsRep S MP.sum MN
      rw [hsame]
      exact hNrep
    · change MN.card≤MP.card
      omega
    · exact hne
  | true =>
    simp only [ho,Bool.not_true] at hlong
    apply contradiction_of_guarded_comparison hu R hR k A hcorridor hpows {A} N
      hAShort (by simp) (by simpa using hlo.le)
      (scaled_descending sm.minus r sm.minusDescending) habsN hroomN (hgN ho) MP
    · change IsRep S MN.sum MP
      rw [←hsame]
      exact hPrep
    · change MP.card≤MN.card
      omega
    · exact Ne.symm hne

/-- The exact registered classification follows once the local corridors
    are established for the first-departure data. The corridor premise is
    explicit here and must be discharged by the full covering argument. -/
theorem classification_of_guarded_corridors {S : Set ℕ}
    (hpos : ∀ a∈S, 0<a)
    (hg : ∀ a∈S, ∃ b∈S, a<b ∧ b≤2*a)
    (hgap : ∀ D : ℕ, ∃ a∈S, ∀ c∈S, a<c → a+D<c) (hu : UniqueSSR S)
    (hcorridors : ∀ (R : ℕ → Multiset ℕ), (∀ n, IsShortest S n (R n)) →
      ∀ k A : ℕ, A∈S → 2^k<A → A<2^(k+1) →
      (∀ e≤k, 2^e∈S) →
      (∀ c∈S, c<A → ∃ e≤k, c=2^e) → GuardedCorridors R k A) :
    S=Set.range (fun k : ℕ => 2^k) := by
  by_contra hne
  obtain ⟨R,hR⟩ := exists_shortest_choice hu
  obtain ⟨k,A,hA,hlo,hhi,hpows,hprefix⟩ := exists_first_departure hpos hg hu hne
  obtain ⟨r,u,L,hodd,huPos,hL,hAeq,hlow,hup,hscale⟩ := departure_odd_scale k A hlo hhi
  have hmod : u%2=1 := by
    obtain ⟨v,hv⟩ := hodd
    omega
  exact no_departure_of_guarded_corridors hpos hgap hu R hR k A r u
    hA hlo hhi hpows hmod hAeq (hcorridors R hR k A hA hlo hhi hpows hprefix)

end IndependentCoins489584.RootAssembly

#print axioms IndependentCoins489584.RootAssembly.no_departure_of_guarded_corridors
#print axioms IndependentCoins489584.RootAssembly.classification_of_guarded_corridors

/- Source section: CorridorInduction.lean -/

namespace IndependentCoins489584.RootAssembly

open IndependentCoins489584.OneSided

/-- A persistent state cannot always admit another persistent state of
    smaller rank, or of the same rank and a smaller exponent. Lower-rank
    mask transfers may increase the exponent; the induction allows that. -/
theorem no_rank_exponent_descent (P : ℕ → ℕ → ℕ → Prop)
    (step : ∀ h e N, P h e N →
      ∃ q p M, P q p M ∧ q≤h ∧ (q=h → p<e)) :
    ∀ h e N, ¬P h e N := by
  intro h
  induction h using Nat.strong_induction_on with
  | h h ihRank =>
    intro e
    induction e using Nat.strong_induction_on with
    | h e ihExponent =>
      intro N hP
      obtain ⟨q,p,M,hnew,hq,hdecrease⟩ := step h e N hP
      rcases lt_or_eq_of_le hq with hlt | heq
      · exact ihRank q hlt p M hnew
      · subst q
        exact ihExponent p (hdecrease rfl) M hnew

/-- The potential uses normalized units of the original binary block.
    A gate must provide an actual next ray, an admissible guard, the strict
    integer measure decrease, and a nonincreasing endpoint potential.
    This is a conditional assembly interface, not a supplied gate theorem. -/
def BudgetedCorridorStep (R : ℕ → Multiset ℕ) (k A : ℕ)
    (room : ℕ → ℕ → ℚ) : Prop :=
  ∀ h e N : ℕ, 1≤h → e+requiredDepth h≤k → 2^k≤N →
    (N:ℚ)+(2:ℚ)^k*room h (k-e)<2*A →
    (∀ t : ℕ, (R (N+t*2^e)).card≤h) →
    ∃ q p M : ℕ, 1≤q ∧ p+requiredDepth q≤k ∧ 2^k≤M ∧
      q≤h ∧ (q=h → p<e) ∧
      (M:ℚ)+(2:ℚ)^k*room q (k-p)≤(N:ℚ)+(2:ℚ)^k*room h (k-e) ∧
      ∀ t : ℕ, (R (M+t*2^p)).card≤q

theorem no_ray_of_budgeted_corridor_step
    (R : ℕ → Multiset ℕ) (k A : ℕ) (room : ℕ → ℕ → ℚ)
    (step : BudgetedCorridorStep R k A room) :
    ∀ h e N : ℕ, 1≤h → e+requiredDepth h≤k → 2^k≤N →
      (N:ℚ)+(2:ℚ)^k*room h (k-e)<2*A →
      ¬∀ t : ℕ, (R (N+t*2^e)).card≤h := by
  let P : ℕ → ℕ → ℕ → Prop := fun h e N =>
    1≤h ∧ e+requiredDepth h≤k ∧ 2^k≤N ∧
      (N:ℚ)+(2:ℚ)^k*room h (k-e)<2*A ∧
      ∀ t : ℕ, (R (N+t*2^e)).card≤h
  have descent : ∀ h e N, P h e N →
      ∃ q p M, P q p M ∧ q≤h ∧ (q=h → p<e) := by
    intro h e N hP
    obtain ⟨hh,he,hN,hroom,hray⟩ := hP
    obtain ⟨q,p,M,hq,hp,hM,hqh,hd,hpotential,hnew⟩ := step h e N hh he hN hroom hray
    refine ⟨q,p,M,?_,hqh,hd⟩
    exact ⟨hq,hp,hM,hpotential.trans_lt hroom,hnew⟩
  intro h e N hh he hN hroom hray
  exact no_rank_exponent_descent P descent h e N ⟨hh,he,hN,hroom,hray⟩

theorem guarded_corridors_of_budgeted_step
    (R : ℕ → Multiset ℕ) (k A : ℕ) (room : ℕ → ℕ → ℚ)
    (hbound : ∀ h e : ℕ, 1≤h → e+requiredDepth h≤k → room h (k-e)≤1)
    (step : BudgetedCorridorStep R k A room) : GuardedCorridors R k A := by
  intro h e N hh he hN hmargin
  apply no_ray_of_budgeted_corridor_step R k A room step h e N hh he hN
  have hreal : (N:ℚ)+(2:ℚ)^k<2*A := by exact_mod_cast hmargin
  have hprod : (2:ℚ)^k*room h (k-e)≤(2:ℚ)^k := by
    simpa using mul_le_mul_of_nonneg_left (hbound h e hh he) (by positivity : 0≤(2:ℚ)^k)
  linarith

/-- Arithmetic interface for a window-transfer lemma and a finite room
    certificate. All lengths are natural integers; only the saved normalized
    potential is rational. -/
theorem transport_corridor_potential (N M travel k : ℕ) (oldRoom newRoom : ℚ)
    (htravel : M≤N+travel)
    (hcharge : (travel:ℚ)+(2:ℚ)^k*newRoom≤(2:ℚ)^k*oldRoom) :
    (M:ℚ)+(2:ℚ)^k*newRoom≤(N:ℚ)+(2:ℚ)^k*oldRoom := by
  have hcast : (M:ℚ)≤(N:ℚ)+travel := by exact_mod_cast htravel
  linarith

theorem fractional_transfer_decreases (h e q p : ℕ)
    (hq : q≤h) (hgain : p+q+1≤e+h) : q≤h ∧ (q=h → p<e) := by
  exact ⟨hq,by omega⟩

end IndependentCoins489584.RootAssembly

#print axioms IndependentCoins489584.RootAssembly.no_rank_exponent_descent
#print axioms IndependentCoins489584.RootAssembly.no_ray_of_budgeted_corridor_step
#print axioms IndependentCoins489584.RootAssembly.guarded_corridors_of_budgeted_step
#print axioms IndependentCoins489584.RootAssembly.transport_corridor_potential
#print axioms IndependentCoins489584.RootAssembly.fractional_transfer_decreases

/- Source section: ClassificationBudget.lean -/

namespace IndependentCoins489584.RootAssembly

open OMA.S_mo_489584 OMA.CoinMaximum489584
open IndependentCoins489584.OneSided

/-- Final assembly interface for the exact original hypotheses. Its two
    remaining certificate premises are the normalized room bound and the
    actual budget-preserving gate at every admissible first-departure state.
    No existence of either certificate is asserted by this theorem. -/
theorem classification_of_budgeted_steps {S : Set ℕ}
    (hpos : ∀ a∈S, 0<a)
    (hg : ∀ a∈S, ∃ b∈S, a<b ∧ b≤2*a)
    (hgap : ∀ D : ℕ, ∃ a∈S, ∀ c∈S, a<c → a+D<c) (hu : UniqueSSR S)
    (room : ℕ → ℕ → ℚ)
    (hroom : ∀ h s : ℕ, 1≤h → requiredDepth h ≤ s → room h s≤1)
    (hsteps : ∀ (R : ℕ → Multiset ℕ), (∀ n, IsShortest S n (R n)) →
      ∀ k A : ℕ, A∈S → 2^k<A → A<2^(k+1) →
      (∀ e≤k, 2^e∈S) →
      (∀ c∈S, c<A → ∃ e≤k, c=2^e) → BudgetedCorridorStep R k A room) :
    S=Set.range (fun k : ℕ => 2^k) := by
  apply classification_of_guarded_corridors hpos hg hgap hu
  intro R hR k A hA hlo hhi hpows hprefix
  apply guarded_corridors_of_budgeted_step R k A room
  · intro h e hh he
    exact hroom h (k-e) hh (by omega)
  · exact hsteps R hR k A hA hlo hhi hpows hprefix

end IndependentCoins489584.RootAssembly

#print axioms IndependentCoins489584.RootAssembly.classification_of_budgeted_steps

/- Source section: WeightedEndpointBounds.lean -/

open Finset
open scoped BigOperators

namespace IndependentCoins489584.WeightedEndpoints

theorem rational_endpoint_sum (f : ℕ → ℚ) (R : ℕ)
    (h : MonotoneOn f (Set.Icc 0 R) ∨ AntitoneOn f (Set.Icc 0 R)) :
    (∑ j ∈ range R, max (f j) (f (j+1))) =
      (∑ j ∈ range R, f j)+max 0 (f R-f 0) := by
  have hi (j : ℕ) (hj : j∈range R) : j∈Set.Icc 0 R ∧ j+1∈Set.Icc 0 R := by
    have hjR := mem_range.mp hj
    simp only [Set.mem_Icc]
    omega
  have hzero : 0∈Set.Icc 0 R := by simp
  have hR : R∈Set.Icc 0 R := by simp
  rcases h with hup | hdown
  · have heq : (∑ j ∈ range R, max (f j) (f (j+1))) = ∑ j ∈ range R, f (j+1) :=
      sum_congr rfl fun j hj => max_eq_right (hup (hi j hj).1 (hi j hj).2 (by omega))
    have hend := hup hzero hR (Nat.zero_le R)
    have he1 := sum_range_succ f R
    have he2 := sum_range_succ' f R
    rw [heq,max_eq_right (by linarith : 0≤f R-f 0)]
    linarith
  · have heq : (∑ j ∈ range R, max (f j) (f (j+1))) = ∑ j ∈ range R, f j :=
      sum_congr rfl fun j hj => max_eq_left (hdown (hi j hj).1 (hi j hj).2 (by omega))
    have hend := hdown hzero hR (Nat.zero_le R)
    rw [heq,max_eq_left (by linarith : f R-f 0≤0),add_zero]

/-- Convex column bounds and endpoint variation suffice; no estimate charges
    the full row twice. This is the source of the sharper tail constants. -/
theorem monotone_array_endpoint_bound {ι : Type*} (I : Finset ι) (R : ℕ)
    (f : ι → ℕ → ℚ) (A J : ℚ)
    (hrows : ∀ i∈I, MonotoneOn (f i) (Set.Icc 0 R) ∨
      AntitoneOn (f i) (Set.Icc 0 R))
    (hcolumns : ∀ j∈range R, (∑ i∈I, f i j)≤A)
    (hvariation : (∑ i∈I, max 0 (f i R-f i 0))≤J) :
    (∑ i∈I, ∑ j∈range R, max (f i j) (f i (j+1)))≤(R:ℚ)*A+J := by
  calc
    _ = ∑ i∈I, ((∑ j∈range R, f i j)+max 0 (f i R-f i 0)) :=
      sum_congr rfl fun i hi => rational_endpoint_sum (f i) R (hrows i hi)
    _ = (∑ j∈range R, ∑ i∈I, f i j)+(∑ i∈I, max 0 (f i R-f i 0)) := by
      rw [sum_add_distrib,Finset.sum_comm]
    _ ≤ (∑ _j∈range R, A)+J :=
      add_le_add (sum_le_sum hcolumns) hvariation
    _ = _ := by simp

theorem convex_square_le (a b u : ℚ) (hu : 0≤u) (hu1 : u≤1) :
    ((1-u)*a+u*b)^2≤(1-u)*a^2+u*b^2 := by
  have h := mul_nonneg (mul_nonneg hu (sub_nonneg.mpr hu1)) (sq_nonneg (a-b))
  nlinarith

theorem interpolation_order (a b : ℚ) (p : ℕ → ℚ) (R : ℕ)
    (hp : MonotoneOn p (Set.Icc 0 R)) :
    MonotoneOn (fun j => (1-p j)*a+p j*b) (Set.Icc 0 R) ∨
      AntitoneOn (fun j => (1-p j)*a+p j*b) (Set.Icc 0 R) := by
  rcases le_total a b with hab | hba
  · left
    intro i hi j hj hij
    have hpij := hp hi hj hij
    nlinarith [mul_nonneg (sub_nonneg.mpr hpij) (sub_nonneg.mpr hab)]
  · right
    intro i hi j hj hij
    have hpij := hp hi hj hij
    nlinarith [mul_nonneg (sub_nonneg.mpr hpij) (sub_nonneg.mpr hba)]

private theorem interpolation_parameter (p : ℕ → ℚ) (R : ℕ)
    (hp : MonotoneOn p (Set.Icc 0 R)) (h0 : p 0=0) (hR : p R=1)
    (j : ℕ) (hj : j∈Set.Icc 0 R) : 0≤p j ∧ p j≤1 := by
  have hlo := hp (by simp : 0∈Set.Icc 0 R) hj (Nat.zero_le j)
  have hhi := hp hj (by simp : R∈Set.Icc 0 R) hj.2
  simpa [h0,hR] using And.intro hlo hhi

theorem interpolated_first_moment {ι : Type*} (I : Finset ι) (R : ℕ)
    (a b : ι → ℚ) (p : ℕ → ℚ) (A J : ℚ)
    (hp : MonotoneOn p (Set.Icc 0 R)) (h0 : p 0=0) (hR : p R=1)
    (ha : (∑ i∈I, a i)≤A) (hb : (∑ i∈I, b i)≤A)
    (hJ : (∑ i∈I, max 0 (b i-a i))≤J) :
    (∑ i∈I, ∑ j∈range R,
      max ((1-p j)*a i+p j*b i) ((1-p (j+1))*a i+p (j+1)*b i))≤(R:ℚ)*A+J := by
  apply monotone_array_endpoint_bound I R (fun i j => (1-p j)*a i+p j*b i) A J
  · intro i _
    exact interpolation_order (a i) (b i) p R hp
  · intro j hj
    have hpr := interpolation_parameter p R hp h0 hR j (by have h := mem_range.mp hj; constructor <;> omega)
    calc
      _ = (1-p j)*(∑ i∈I, a i)+p j*(∑ i∈I, b i) := by
        rw [sum_add_distrib,←mul_sum,←mul_sum]
      _ ≤ (1-p j)*A+p j*A := add_le_add
        (mul_le_mul_of_nonneg_left ha (by linarith [hpr.2]))
        (mul_le_mul_of_nonneg_left hb hpr.1)
      _ = A := by ring
  · simpa only [h0,hR,sub_zero,sub_self,one_mul,zero_mul,add_zero,zero_add] using hJ

theorem interpolated_second_moment {ι : Type*} (I : Finset ι) (R : ℕ)
    (a b : ι → ℚ) (p : ℕ → ℚ) (A J : ℚ)
    (hp : MonotoneOn p (Set.Icc 0 R)) (h0 : p 0=0) (hR : p R=1)
    (ha0 : ∀ i∈I, 0≤a i) (hb0 : ∀ i∈I, 0≤b i)
    (ha : (∑ i∈I, (a i)^2)≤A) (hb : (∑ i∈I, (b i)^2)≤A)
    (hJ : (∑ i∈I, max 0 ((b i)^2-(a i)^2))≤J) :
    (∑ i∈I, ∑ j∈range R,
      max (((1-p j)*a i+p j*b i)^2) (((1-p (j+1))*a i+p (j+1)*b i)^2))≤(R:ℚ)*A+J := by
  apply monotone_array_endpoint_bound I R (fun i j => ((1-p j)*a i+p j*b i)^2) A J
  · intro i hi
    have hn (j : ℕ) (hj : j∈Set.Icc 0 R) : 0≤(1-p j)*a i+p j*b i := by
      have hpr := interpolation_parameter p R hp h0 hR j hj
      exact add_nonneg (mul_nonneg (by linarith [hpr.2]) (ha0 i hi)) (mul_nonneg hpr.1 (hb0 i hi))
    rcases interpolation_order (a i) (b i) p R hp with hup | hdown
    · exact Or.inl (fun j hj l hl hjl => pow_le_pow_left₀ (hn j hj) (hup hj hl hjl) 2)
    · exact Or.inr (fun j hj l hl hjl => pow_le_pow_left₀ (hn l hl) (hdown hj hl hjl) 2)
  · intro j hj
    have hpr := interpolation_parameter p R hp h0 hR j (by have h := mem_range.mp hj; constructor <;> omega)
    calc
      _ ≤ ∑ i∈I, ((1-p j)*(a i)^2+p j*(b i)^2) :=
        sum_le_sum fun i _ => convex_square_le (a i) (b i) (p j) hpr.1 hpr.2
      _ = (1-p j)*(∑ i∈I, (a i)^2)+p j*(∑ i∈I, (b i)^2) := by
        rw [sum_add_distrib,←mul_sum,←mul_sum]
      _ ≤ (1-p j)*A+p j*A := add_le_add
        (mul_le_mul_of_nonneg_left ha (by linarith [hpr.2]))
        (mul_le_mul_of_nonneg_left hb hpr.1)
      _ = A := by ring
  · simpa only [h0,hR,sub_zero,sub_self,one_mul,zero_mul,add_zero,zero_add] using hJ

end IndependentCoins489584.WeightedEndpoints

#print axioms IndependentCoins489584.WeightedEndpoints.rational_endpoint_sum
#print axioms IndependentCoins489584.WeightedEndpoints.monotone_array_endpoint_bound
#print axioms IndependentCoins489584.WeightedEndpoints.convex_square_le
#print axioms IndependentCoins489584.WeightedEndpoints.interpolated_first_moment
#print axioms IndependentCoins489584.WeightedEndpoints.interpolated_second_moment
