import GuardedCoinBridge
import OneSidedMasks
import CoinRootReduction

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
