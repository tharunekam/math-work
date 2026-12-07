module
prelude
public import ForwardRayScalars
public import ForwardAnchorBands
public import ForwardBandLedger

@[expose] public section
namespace Erdos41.TranslatedForwardMovingDip
open FullForwardGapCount ForwardAnchorBands ForwardRayScalars

/-- Localize any offset-independent packing budget at one actual site. -/
theorem of_budget (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A) (p n : Nat)
    (floor : ∀ H,n≤H → H≤p*(A ∩ Set.Icc 1 H).ncard^3) (M s k E W : Nat)
    (large : n≤s^3) (sp : 0<s) (w : Nat → Nat)
    (bounded : ∀ T : Finset Nat,(∀ a∈T,a∈A) → ∑ a ∈ T,w a ≤ E*(2*s^3))
    (many : 2*((8*(p+1))*M)*E<k*W) :
    ∃ a∈A, s^3<a ∧ a≤((8*(p+1))^k*s)^3 ∧ M^3*a*(w a)^3<(W*s^3)^3 := by
  classical
  let b := 8*(p+1)
  let t := scale b s
  let T (i : Nat) := band A (t i) (t (i+1))
  have bp : 0<b := by dsimp [b]; omega
  have inc {i j : Nat} (ij : i≤j) : t i≤t j := mono b s i j bp ij
  have st (i : Nat) : s≤t i := first b s i bp
  have step (i : Nat) : t (i+1) = b*t i := succ b s i
  have noCommon {i j a : Nat} (lt : i<j) (left : a∈T i) (right : a∈T j) : False := by
    have hi := ((band_member _ _ _ _).mp left).2.2
    have lo := ((band_member _ _ _ _).mp right).2.1
    exact (Nat.not_lt_of_ge (hi.trans (Nat.pow_le_pow_left (inc lt) 3))) lo
  have disj (i : Nat) (_hi : i ∈ Finset.range k) (j : Nat) (_hj : j ∈ Finset.range k)
      (ne : i ≠ j) : Disjoint (T i) (T j) := by
    apply Finset.disjoint_left.mpr
    intro a ai aj
    rcases Nat.lt_or_ge i j with lt | le
    · exact noCommon lt ai aj
    · exact noCommon (show j < i by omega) aj ai
  have old (i : Nat) (_hi : i<k) (a : Nat) (mem : a∈T i) : a∈A :=
    ((band_member _ _ _ _).mp mem).1
  have positive (i : Nat) (_hi : i<k) : 0<t i := sp.trans_le (st i)
  have dense (i : Nat) (_hi : i<k) : t i ≤ (T i).card := by
    have late := large.trans (Nat.pow_le_pow_left (st (i+1)) 3)
    have lb := floor ((t (i+1))^3) late
    change t i ≤ (band A (t i) (t (i+1))).card
    rw [step] at lb ⊢
    exact enough A B p _ (sp.trans_le (st i)) lb
  let U := (Finset.range k).biUnion T
  have budget : ∑ a ∈ U,w a ≤ E*(2*s^3) := by
    apply bounded U
    intro a ha
    obtain ⟨i,hi,mem⟩ := Finset.mem_biUnion.mp ha
    exact old i (Finset.mem_range.mp hi) a mem
  have high : b*M*(E*(2*s^3))<k*(W*s^3) := by
    have eq : b*M*(E*(2*s^3)) = (2*(b*M)*E)*s^3 := by ac_rfl
    rw [eq,←Nat.mul_assoc k W (s^3)]
    exact Nat.mul_lt_mul_of_pos_right many (Nat.pow_pos sp)
  obtain ⟨i,hi,a,mem,low⟩ := ForwardBandLedger.of_budget w (W*s^3) (b*M) k (E*(2*s^3))
    high T t disj positive dense budget
  obtain ⟨site,lower,upper⟩ := (band_member _ _ _ _).mp mem
  refine ⟨a,site,(Nat.pow_le_pow_left (st i) 3).trans_lt lower,?_,?_⟩
  · exact upper.trans (Nat.pow_le_pow_left (inc hi) 3)
  · rw [step] at upper
    exact derivative b M (t i) a _ _ upper low

/-- For any finitely supported probability on translations, represented by positive
total integer weight, a small weighted-mean derivative occurs in the very same rank window.
The bound on a is independent of the shifts, their number, and their weights. -/
theorem mixture (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A) (p n : Nat)
    (floor : ∀ H,n≤H → H≤p*(A ∩ Set.Icc 1 H).ncard^3) (Q : Finset Nat) (weight : Nat → Nat) (weightPos : 0<∑ q ∈ Q,weight q) (M s : Nat)
    (large : n≤s^3) (sp : 0<s) :
    ∃ a∈A, s^3<a ∧ a≤((8*(p+1))^(2*((8*(p+1))*M)+1)*s)^3 ∧
      M^3*a*(∑ q ∈ Q,weight q*(cumulative A (q+a+s^3)-cumulative A (q+a)))^3<((∑ q ∈ Q,weight q)*s^3)^3 := by
  classical
  let W := ∑ q ∈ Q,weight q
  apply of_budget A B p n floor M s (2*((8*(p+1))*M)+1) W W large sp
    (fun a => ∑ q ∈ Q,weight q*(cumulative A (q+a+s^3)-cumulative A (q+a)))
  · exact fun T old => FullForwardGapCount.mixture A B T old Q weight (s^3)
  · exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) weightPos

/-- One genuine anchor has a small *sum* of full gap increments at every member of
an arbitrary finite family of nonnegative translations. The location bound depends
only on the cardinality of that family. -/
theorem family (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A) (p n : Nat)
    (floor : ∀ H,n≤H → H≤p*(A ∩ Set.Icc 1 H).ncard^3) (Q : Finset Nat) (M s : Nat)
    (large : n≤s^3) (sp : 0<s) :
    ∃ a∈A, s^3<a ∧ a≤((8*(p+1))^(2*((8*(p+1))*M)*Q.card+1)*s)^3 ∧
      M^3*a*(∑ q ∈ Q,(cumulative A (q+a+s^3)-cumulative A (q+a)))^3<(s^3)^3 := by
  classical
  have raw := of_budget A B p n floor M s (2*((8*(p+1))*M)*Q.card+1) Q.card 1 large sp
    (fun a => ∑ q ∈ Q,(cumulative A (q+a+s^3)-cumulative A (q+a)))
    (fun T old => FullForwardGapCount.weighted A B T old Q (s^3))
    (by rw [Nat.mul_one]; exact Nat.lt_succ_self _)
  simpa only [Nat.one_mul] using raw

/-- The displacement q can be chosen independently at every scale with no change
to the range in which a genuine small-derivative anchor is guaranteed. -/
theorem shifted (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A) (p n : Nat)
    (floor : ∀ H,n≤H → H≤p*(A ∩ Set.Icc 1 H).ncard^3) (q M s : Nat)
    (large : n≤s^3) (sp : 0<s) :
    ∃ a∈A, s^3<a ∧ a≤((8*(p+1))^(2*((8*(p+1))*M)+1)*s)^3 ∧
      M^3*a*(cumulative A (q+a+s^3)-cumulative A (q+a))^3<(s^3)^3 := by
  simpa only [Finset.card_singleton,Nat.mul_one,Finset.sum_singleton]
    using family A B p n floor {q} M s large sp


/-- Either the original normalized count has zero lower limit, or every large
scale admits a common anchor test for every finite weighted ensemble of translations.
The size of the physical window is uniform in that ensemble. -/
theorem alternative (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A) :
    Filter.atTop.liminf (fun H : Nat => ((A ∩ Set.Icc 1 H).ncard : ℝ)/(H:ℝ)^(1/3:ℝ))=0 ∨
      ∀ M : Nat, ∃ L n : Nat, ∀ s : Nat,n≤s → 0<s →
        ∀ (Q : Finset Nat) (weight : Nat → Nat),0<∑ q ∈ Q,weight q →
          ∃ a∈A,s^3<a ∧ a≤L*s^3 ∧
            M^3*a*(∑ q ∈ Q,weight q*(cumulative A (q+a+s^3)-cumulative A (q+a)))^3<
              ((∑ q ∈ Q,weight q)*s^3)^3 := by
  classical
  by_cases zero : Filter.atTop.liminf (fun H : Nat =>
    ((A ∩ Set.Icc 1 H).ncard : ℝ)/(H:ℝ)^(1/3:ℝ))=0
  · exact Or.inl zero
  have late : ¬ ∀ p : Nat,0<p → ∀ n : Nat, ∃ H,n≤H ∧ p*(A∩Set.Icc 1 H).ncard^3<H := by
    intro frequent
    exact zero (CofinalZeroRatio.zero _ frequent)
  push Not at late
  obtain ⟨p,_,n,floor⟩ := late
  right
  intro M
  let b := 8*(p+1)
  let k := 2*(b*M)+1
  refine ⟨(b^k)^3,n,?_⟩
  intro s large pos Q weight mass
  have threshold := large.trans (Nat.le_self_pow (by decide : 3 ≠ 0) s)
  obtain ⟨a,site,lo,hi,small⟩ := mixture A B p n floor Q weight mass M s threshold pos
  change a≤(b^k*s)^3 at hi
  rw [Nat.mul_pow (b^k) s 3] at hi
  exact ⟨a,site,lo,hi,small⟩

end Erdos41.TranslatedForwardMovingDip
#print axioms Erdos41.TranslatedForwardMovingDip.family
#print axioms Erdos41.TranslatedForwardMovingDip.shifted
#print axioms Erdos41.TranslatedForwardMovingDip.mixture
#print axioms Erdos41.TranslatedForwardMovingDip.of_budget
#print axioms Erdos41.TranslatedForwardMovingDip.alternative
