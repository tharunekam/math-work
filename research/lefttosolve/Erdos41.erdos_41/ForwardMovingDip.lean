module
prelude
public import ForwardRayScalars
public import ForwardAnchorBands
public import ForwardBandLedger

@[expose] public section
namespace Erdos41.ForwardMovingDip
open FullForwardGapCount ForwardAnchorBands ForwardRayScalars

/-- In a nonzero-density counterexample, at each sufficiently large cubic width R=s³
some genuine anchor in a bounded multiplicative range has arbitrarily small normalized
forward increment of the full gap count. -/
theorem dip (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A) (p n : Nat)
    (floor : ∀ H,n≤H → H≤p*(A ∩ Set.Icc 1 H).ncard^3) (M s : Nat)
    (large : n≤s^3) (sp : 0<s) :
    ∃ a∈A, s^3<a ∧ a≤((8*(p+1))^(2*((8*(p+1))*M)+1)*s)^3 ∧
      M^3*a*(cumulative A (a+s^3)-cumulative A a)^3<(s^3)^3 := by
  classical
  let b := 8*(p+1)
  let k := 2*(b*M)+1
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
  obtain ⟨i,hi,a,mem,low⟩ := ForwardBandLedger.witness A B (s^3) (b*M) k
    (Nat.pow_pos sp) (by dsimp [k]; omega) T t disj old positive dense
  obtain ⟨site,lower,upper⟩ := (band_member _ _ _ _).mp mem
  refine ⟨a,site,(Nat.pow_le_pow_left (st i) 3).trans_lt lower,?_,?_⟩
  · exact upper.trans (Nat.pow_le_pow_left (inc hi) 3)
  · rw [step] at upper
    exact derivative b M (t i) a _ _ upper low

end Erdos41.ForwardMovingDip
#print axioms Erdos41.ForwardMovingDip.dip
