import W51ShortRunDurations
import W51ForcedRunInverse

/-! The released western row is a permutation at every dyadic
precision. Its boundary trace after release is another permutation,
even for an arbitrary prescribed driver. Combining the two gives
exact residue counts for the complete short-black transition table. -/
namespace W51.ShortRunCylinders

open W51.ForcedPacked W51.ForcedRunJump W51.ForcedRunInverse
open W51.ForcedPrefixes W51.ShortRunTransitions W51.ShortRunDurations

private def low (n K : Nat) (i : Fin K) := n.testBit i.val

private theorem encoded (w : Nat → Bool) (n K : Nat) (i : Fin K) :
    encode w K (low n K) i=cells w n i.val 0 := by
  apply prefix_local (W51.ForcedHalf.simulate_evolves w (pad (low n K))) (physical w n) K
  · intro j early
    change (if h : j<K then low n K ⟨j,h⟩ else false)=n.testBit j
    rw [dif_pos early]
    rfl
  · have room := i.isLt
    omega

/-- Exactly one residue of the original western high input produces
any prescribed K-bit western trace after the black run is released. -/
theorem trace_class (w : Nat → Bool) (d K : Nat) (word : Fin K → Bool) :
    ∃ a, a<2^K ∧ ∀ q,
      (∀ i : Fin K, cells w (burst d q) i.val 0=word i) ↔ q%2^K=a := by
  let back := decode w K word
  let y := W51.SevenHistory.pack (pad back) K 0
  have bit (i : Fin K) : y.testBit i.val=back i := by
    have eq := W51.SevenHistory.packed_value (pad back) K 0 i.val i.isLt
    simpa only [y,Nat.zero_add,pad,dif_pos i.isLt] using eq
  obtain ⟨a,⟨small,preimage⟩,_⟩ := unique_input d y K
  rw [run_state] at preimage
  refine ⟨a,small,?_⟩
  intro q
  have residue : burst d q%2^K=y%2^K ↔ q%2^K=a := by
    rw [←preimage,residue_iff,Nat.mod_eq_of_lt small]
  rw [←residue,same_mod]
  constructor
  · intro agree
    have inputs : low (burst d q) K=back := by
      apply encode_injective w K
      funext i
      exact (encoded w _ K i).trans ((agree i).trans (congrFun (encode_decode w K word) i).symm)
    intro j smallJ
    exact (congrFun inputs ⟨j,smallJ⟩).trans (bit ⟨j,smallJ⟩).symm
  · intro bits i
    have inputs : low (burst d q) K=back := by
      funext j
      exact (bits j.val j.isLt).trans (bit j)
    rw [←encoded w _ K i,inputs]
    exact congrFun (encode_decode w K word) i

private def profileWord (h g : Nat) (i : Fin (h+g+1)) := decide (h≤i.val ∧ i.val<h+g)

private theorem profile_word (n h g : Nat) (positive : 0<g) :
    (∀ i : Fin (h+g+1), cells (fun _ => false) n i.val 0=profileWord h g i) ↔ Profile n h g := by
  constructor
  · intro word
    refine ⟨?_,?_,?_,positive⟩
    · intro t early
      have eq := word ⟨t,by omega⟩
      change cells (fun _ => false) n t 0=decide (h≤t ∧ t<h+g) at eq
      rwa [decide_eq_false (by omega)] at eq
    · intro t lower upper
      have eq := word ⟨t,by omega⟩
      change cells (fun _ => false) n t 0=decide (h≤t ∧ t<h+g) at eq
      rwa [decide_eq_true ⟨lower,upper⟩] at eq
    · have eq := word ⟨h+g,by omega⟩
      change cells (fun _ => false) n (h+g) 0=decide (h≤h+g ∧ h+g<h+g) at eq
      rwa [decide_eq_false (by omega)] at eq
  · rintro ⟨zero,one,last,_⟩ i
    change cells (fun _ => false) n i.val 0=decide (h≤i.val ∧ i.val<h+g)
    have upper := i.isLt
    by_cases lo : i.val<h
    · rw [zero i.val lo,decide_eq_false (by omega)]
    · by_cases mid : i.val<h+g
      · rw [one i.val (by omega) mid,decide_eq_true (by omega)]
      · rw [show i.val=h+g by omega,last,decide_eq_false (by omega)]

/-- For every h≥0 and g>0, a unique residue modulo 2^(h+g+1)
has exactly h initial white observations and then g black ones.
Its least representative realizes this profile on a finite row. -/
theorem profile_class (d h g : Nat) (positive : 0<g) :
    ∃ a, a<2^(h+g+1) ∧ ∀ q, Profile (burst d q) h g ↔ q%2^(h+g+1)=a := by
  obtain ⟨a,small,all⟩ := trace_class (fun _ => false) d (h+g+1) (profileWord h g)
  exact ⟨a,small,fun q => (profile_word _ h g positive).symm.trans (all q)⟩

private def cutoffWord (j k : Nat) (i : Fin (k+1)) :=
  if i.val<k then decide (j≤i.val) else !decide (j≤i.val)

private theorem cutoff_word (n j k : Nat) :
    (∀ i : Fin (k+1), cells (fun _ => false) n i.val 0=cutoffWord j k i) ↔ Readout n j k := by
  constructor
  · intro word
    constructor
    · intro t early
      have eq := word ⟨t,by omega⟩
      change cells (fun _ => false) n t 0=(if t<k then decide (j≤t) else !decide (j≤t)) at eq
      rwa [if_pos early] at eq
    · have eq := word ⟨k,by omega⟩
      change cells (fun _ => false) n k 0=(if k<k then decide (j≤k) else !decide (j≤k)) at eq
      rw [if_neg (Nat.lt_irrefl _)] at eq
      rw [eq]
      cases decide (j≤k) <;> decide
  · rintro ⟨before,last⟩ i
    by_cases early : i.val<k
    · simpa only [cutoffWord,if_pos early] using before i.val early
    · have atEnd : i.val=k := by have bound := i.isLt; omega
      change cells (fun _ => false) n i.val 0=(if i.val<k then decide (j≤i.val) else !decide (j≤i.val))
      rw [if_neg early,atEnd]
      cases a : cells (fun _ => false) n k 0 <;> cases b : decide (j≤k) <;> simp_all

/-- For every attainable eastern distance D and requested following
white length k+1, exactly one western residue modulo 2^(k+1) realizes
the pair. Its size is independent of the distance and the black length. -/
theorem physical_class (d D k : Nat) (short : d+1≤8) (positive : 0<D)
    (allowed : W51.ShortBlackDistanceLimit.DistanceSet (d+1) D) :
    ∃ a, a<2^(k+1) ∧ ∀ q, Occurs d q D k ↔ q%2^(k+1)=a := by
  obtain ⟨a,small,all⟩ := trace_class (fun _ => false) d (k+1) (cutoffWord (D-1) k)
  refine ⟨a,small,?_⟩
  intro q
  have physical : Occurs d q D k ↔ Readout (burst d q) (D-1) k := by
    exact (joint_iff d q D k short positive).trans ⟨And.right,fun read => ⟨allowed,read⟩⟩
  exact physical.trans ((cutoff_word _ _ _).symm.trans (all q))

/-- Every shape of the short-black white-duration spectrum really
occurs. The same western residue works simultaneously for all k. -/
theorem all_spectra (d h g : Nat) (short : d+1≤3) (positive : 0<g) :
    ∃ a, a<2^(h+g+1) ∧ ∀ q, q%2^(h+g+1)=a → ∀ k,
      (∃ D, 0<D ∧ Occurs d q D k) ↔ k≤h ∨ k=h+g := by
  obtain ⟨a,small,profiles⟩ := profile_class d h g positive
  exact ⟨a,small,fun q inClass k => short_spectrum d q h g k short ((profiles q).mpr inClass)⟩

#print axioms trace_class
#print axioms profile_class
#print axioms physical_class
#print axioms all_spectra
end W51.ShortRunCylinders
