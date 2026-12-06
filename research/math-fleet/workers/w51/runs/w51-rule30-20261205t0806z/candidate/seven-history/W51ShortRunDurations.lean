import W51ShortRunTransitions
import W51WhiteWallBlocks
import W51ForcedRunWidth

/-! Collapse all eastern threshold comparisons after a black run to
two autonomous western run lengths. The correspondence with the signed
valuation of the western row is due to Condrey and the sponsor's
RunReadoutFactors. Here the readout is derived directly from Rule 30
and paired with finite whole-configuration realizability. -/
namespace W51.ShortRunDurations

open W51.ForcedPacked W51.ForcedRunClock W51.ForcedRunJump
open W51.WhiteWallInteger W51.WhiteWallBlocks W51.ShortRunTransitions
open W51.ShortBlackDistanceLimit

def durationIndex (h g j : Nat) : Nat :=
  if j=h then h+g else min h j

/-- The all-white boundary clock has h initial white ticks followed by
g black ticks. At the last recorded tick the boundary is white again. -/
def Profile (n h g : Nat) : Prop :=
  (∀ i, i<h → cells (fun _ => false) n i 0=false) ∧
  (∀ i, h≤i → i<h+g → cells (fun _ => false) n i 0=true) ∧
  cells (fun _ => false) n (h+g) 0=false ∧ 0<g

private theorem orbit_bit (n t : Nat) : cells (fun _ => false) n t 0=(orbit n t).testBit 0 :=
  ((W51.ForcedWordReduction.from_initial _ (western n) n (integer_half n).1 (fun _ => rfl)) t 0).symm

private theorem reset (n h t : Nat) :
    cells (fun _ => false) (orbit n h) t 0=cells (fun _ => false) n (h+t) 0 := by
  rw [orbit_bit,orbit_bit,orbit_from]

theorem profile_of_orders (n h g : Nat) (bottom : Exact n h)
    (run : Exact (3*orbit n h+1) g) : Profile n h g := by
  have zeroBlock : ∀ i, i<h → orbit n i%2=0 := by
    simpa only [Nat.zero_add] using (white_block_iff n 0 h).mpr bottom.1
  have on : cells (fun _ => false) n h 0=true := by
    cases e : cells (fun _ => false) n h 0 with
    | true => rfl
    | false =>
      exfalso
      apply bottom.2
      apply (white_block_iff n 0 (h+1)).mp
      intro i hi
      rw [Nat.zero_add]
      by_cases low : i<h
      · exact zeroBlock i low
      · have eq : i=h := by omega
        subst i
        rw [orbit_bit] at e
        exact Nat.mod_two_eq_zero_iff_testBit_zero.mpr e
  have blackRun := W51.InitialValuation.first_change true (orbit n h) g run.1 run.2
  have ones (t : Nat) (small : t<g) : cells (fun _ => false) n (h+t) 0=true :=
    (reset n h t).symm.trans (blackRun.1 t small)
  have changeAt : cells (fun _ => false) n (h+g) 0≠true := by
    rw [←reset n h g]
    exact blackRun.2
  refine ⟨fun i hi => (orbit_bit n i).trans (Nat.mod_two_eq_zero_iff_testBit_zero.mp (zeroBlock i hi)),?_,?_,?_⟩
  · intro i lo hi
    have one := ones (i-h) (by omega)
    rwa [show h+(i-h)=i by omega] at one
  · cases eq : cells (fun _ => false) n (h+g) 0 with
    | false => rfl
    | true => exact False.elim (changeAt eq)
  · by_cases positive : 0<g
    · exact positive
    · have z : g=0 := by omega
      subst g
      exact False.elim (changeAt on)

theorem profile_exists (n : Nat) (positive : 0<n) :
    ∃ h g, Exact n h ∧ Exact (3*orbit n h+1) g ∧ Profile n h g := by
  obtain ⟨h,one⟩ := exact_order_exists n positive
  obtain ⟨g,two⟩ := exact_order_exists (3*orbit n h+1) (by omega)
  exact ⟨h,g,one,two,profile_of_orders n h g one two⟩

private theorem first_unique (n j a b : Nat) (ha : Readout n j a) (hb : Readout n j b) : a=b := by
  by_cases low : a<b
  · exact False.elim (ha.2 (hb.1 a low))
  · by_cases high : b<a
    · exact False.elim (hb.2 (ha.1 b high))
    · omega

/-- For any eastern distance the answer is the earlier initial
transition, except that coincident transitions cancel until h+g. -/
theorem readout_iff (n h g j k : Nat) (shape : Profile n h g) :
    Readout n j k ↔ k=durationIndex h g j := by
  obtain ⟨zeros,ones,last,pos⟩ := shape
  have expected : Readout n j (durationIndex h g j) := by
    by_cases equal : j=h
    · subst j
      rw [durationIndex,if_pos rfl]
      constructor
      · intro i hi
        by_cases low : i<h
        · rw [zeros i low,decide_eq_false (by omega)]
        · rw [ones i (by omega) hi,decide_eq_true (by omega)]
      · rw [last,decide_eq_true (by omega)]
        decide
    · by_cases less : j<h
      · rw [durationIndex,if_neg equal,Nat.min_eq_right (by omega)]
        constructor
        · intro i hi
          rw [zeros i (by omega),decide_eq_false (by omega)]
        · rw [zeros j less,decide_eq_true (Nat.le_refl j)]
          decide
      · rw [durationIndex,if_neg equal,Nat.min_eq_left (by omega)]
        constructor
        · intro i hi
          rw [zeros i hi,decide_eq_false (by omega)]
        · rw [ones h (Nat.le_refl _) (by omega),decide_eq_false (by omega)]
          decide
  constructor
  · exact fun hK => first_unique n j k _ hK expected
  · intro eq
    rw [eq]
    exact expected

private theorem shell_pos {n k : Nat} (fit : W51.ForcedRunWidth.Shell n k) : 0<n :=
  Nat.lt_of_lt_of_le (Nat.pow_pos (by decide) _) fit.1

theorem burst_positive (d q : Nat) : 0<burst d q := by
  by_cases z : q=0
  · subst q
    by_cases e : d%2=0
    · exact shell_pos (W51.ForcedRunWidth.zero_even d e)
    · exact shell_pos (W51.ForcedRunWidth.zero_odd d e)
  · have fit : W51.ForcedRunWidth.Shell q q.log2 := by
      constructor
      · by_cases inside : 2^q.log2≤q
        · exact inside
        · have bad := (Nat.log2_lt z).mpr (show q<2^q.log2 by omega)
          omega
      · exact (Nat.log2_lt z).mp (Nat.lt_succ_self q.log2)
    exact shell_pos (W51.ForcedRunWidth.burst_shell d q q.log2 fit)

def Occurs (d q D k : Nat) : Prop :=
  ∃ (s : Nat → Int → Bool) (B : Int), W51.SevenHistory.Evolves s ∧
    (∀ x, x < -(lift d q : Int)-1 ∨ B<x → s 0 x=false) ∧
    (∀ i, W51.PhysicalBlackRun.west s 0 0 0 i=(lift d q).testBit i) ∧
    W51.BlackWave.EndRun s 0 (d+1) 0 ∧ W51.ShortBlackRelease.FirstEast s (d+1) 0 (D-1) ∧
    W51.PhysicalRunPair.WhiteRun s (d+1) 0 k

/-- Exactly one of two western transitions determines each jointly
realizable spatial/temporal pair, even for an arbitrary high input q. -/
theorem closed_joint (d q h g D k : Nat) (short : d+1≤8) (positive : 0<D)
    (shape : Profile (burst d q) h g) :
    Occurs d q D k ↔ DistanceSet (d+1) D ∧ k=durationIndex h g (D-1) := by
  exact (joint_iff d q D k short positive).trans (and_congr_right (fun _ => readout_iff _ h g _ k shape))

/-- Following one, two or three black ticks, precisely the white
lengths 1 through h+1 occur, together with the single outlier h+g+1. -/
theorem short_spectrum (d q h g k : Nat) (short : d+1≤3) (shape : Profile (burst d q) h g) :
    (∃ D, 0<D ∧ Occurs d q D k) ↔ k≤h ∨ k=h+g := by
  constructor
  · rintro ⟨D,positive,actual⟩
    obtain ⟨_,eq⟩ := (closed_joint d q h g D k (by omega) positive shape).mp actual
    by_cases same : D-1=h
    · exact Or.inr (by simpa only [durationIndex,if_pos same] using eq)
    · rw [durationIndex,if_neg same] at eq
      exact Or.inl (by rw [eq]; exact Nat.min_le_left _ _)
  · intro valid
    let j := if k=h+g then h else if k=h then h+1 else k
    refine ⟨j+1,by omega,(closed_joint d q h g (j+1) k (by omega) (by omega) shape).mpr ⟨Or.inl short,?_⟩⟩
    rw [show j+1-1=j by omega]
    have pos := shape.2.2.2
    by_cases large : k=h+g
    · have cut : j=h := by simp only [j,if_pos large]
      rw [cut,durationIndex,if_pos rfl]
      exact large
    · have low : k≤h := by omega
      by_cases equal : k=h
      · have cut : j=h+1 := by simp only [j,if_neg large,if_pos equal]
        rw [cut,durationIndex,if_neg (by omega),Nat.min_eq_left (by omega),equal]
      · have cut : j=k := by simp only [j,if_neg large,if_neg equal]
        rw [cut,durationIndex,if_neg equal,Nat.min_eq_right low]

#print axioms profile_of_orders
#print axioms profile_exists
#print axioms readout_iff
#print axioms burst_positive
#print axioms closed_joint
#print axioms short_spectrum
end W51.ShortRunDurations
