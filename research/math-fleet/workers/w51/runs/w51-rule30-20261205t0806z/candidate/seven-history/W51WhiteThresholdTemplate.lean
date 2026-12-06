import W51ShortRunDurations

/-! Explicit infinite western half for a terminal white-front step at
distance j. Condrey and the sponsor's RunReadoutFactors give the
signed scalar 3*N+(-2)^j. The triangular comparison below recovers the
coincident-front case using the odd part of N alone, with no packed
orbit iterations or signed arithmetic. -/
namespace W51.WhiteThresholdTemplate

open W51.ForcedHalf W51.ForcedPacked W51.ForcedRunClock
open W51.InitialValuation W51.ShortRunTransitions W51.ShortRunDurations

def ray (j i : Nat) := decide (j≤i ∧ (i=j ∨ i%2=0))

private theorem move (j : Nat) : W51.ForcedHalf.step false (ray j)=ray (j-1) := by
  funext i
  cases i with
  | zero =>
    change xor (ray j 1) (ray j 0 || false)=ray (j-1) 0
    by_cases a : j≤1 ∧ (1=j ∨ 1%2=0) <;>
      by_cases b : j≤0 ∧ (0=j ∨ 0%2=0) <;>
      by_cases c : j-1≤0 ∧ (0=j-1 ∨ 0%2=0) <;>
      simp only [ray,a,b,c,decide_true,decide_false] <;> first | rfl | omega
  | succ i =>
    change xor (ray j (i+2)) (ray j (i+1) || ray j i)=ray (j-1) (i+1)
    by_cases a : j≤i+2 ∧ (i+2=j ∨ (i+2)%2=0) <;>
      by_cases b : j≤i+1 ∧ (i+1=j ∨ (i+1)%2=0) <;>
      by_cases c : j≤i ∧ (i=j ∨ i%2=0) <;>
      by_cases e : j-1≤i+1 ∧ (i+1=j-1 ∨ (i+1)%2=0) <;>
      simp only [ray,a,b,c,e,decide_true,decide_false] <;> first | rfl | omega

def plane (j t i : Nat) := ray (j-t) i

theorem evolves (j : Nat) : W51.ForcedHalf.Evolves (fun _ => false) (plane j) := by
  have one (t i : Nat) : plane j (t+1) i=W51.ForcedHalf.step false (plane j t) i := by
    change ray (j-(t+1)) i=W51.ForcedHalf.step false (ray (j-t)) i
    rw [move,show j-(t+1)=j-t-1 by omega]
  exact ⟨fun t => one t 0,fun t i => one t (i+1)⟩

theorem boundary (j t : Nat) : plane j t 0=decide (j≤t) := by
  change decide (j-t≤0 ∧ (0=j-t ∨ 0%2=0))=decide (j≤t)
  by_cases early : j≤t
  · rw [decide_eq_true early,decide_eq_true (by omega)]
  · rw [decide_eq_false early,decide_eq_false (by omega)]

theorem window (n j k : Nat) :
    (∀ i, i<k → cells (fun _ => false) n i 0=decide (j≤i)) ↔
      ∀ i, i<k → n.testBit i=ray j i := by
  constructor
  · intro output i early
    apply Classical.byContradiction
    intro ne
    obtain ⟨z,le,first⟩ := first_of_mismatch (fun i => n.testBit i) (ray j) i ne
    have clash := (first_observation (physical (fun _ => false) n) (evolves j) z 0 first).2
    apply clash
    rw [Nat.zero_add,boundary,output z (by omega)]
  · intro input i early
    have agrees := W51.ForcedPrefixes.prefix_local (physical (fun _ => false) n) (evolves j) k
      (fun a low => input a low) i 0 (by omega)
    exact agrees.trans (boundary j i)

/-- Reading the two-sided physical white threshold is the same as
reading the first differing bit from a single explicit static ray. -/
theorem readout_iff_first (n j k : Nat) :
    Readout n j k ↔ First (fun i => n.testBit i) (ray j) k := by
  constructor
  · rintro ⟨before,last⟩
    have earlier := (window n j k).mp before
    refine ⟨earlier,?_⟩
    intro matchBit
    apply last
    apply (window n j (k+1)).mpr _ k (by omega)
    intro i hi
    by_cases lt : i<k
    · exact earlier i lt
    · rwa [show i=k by omega]
  · intro initial
    obtain ⟨before,last⟩ := first_observation (physical (fun _ => false) n) (evolves j) k 0 initial
    refine ⟨fun t hi => ?_,?_⟩
    · simpa only [Nat.zero_add,boundary] using before t hi
    · simpa only [Nat.zero_add,boundary] using last

private theorem parity (i : Nat) : alternating i=decide (i%2=1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change (!alternating i)=decide ((i+1)%2=1)
    rw [ih]
    by_cases odd : i%2=1
    · rw [decide_eq_true odd,decide_eq_false (by omega)] <;> rfl
    · rw [decide_eq_false odd,decide_eq_true (by omega)] <;> rfl

private theorem tail (h i : Nat) : ray h (h+1+i)=stripe (decide (h%2=1)) i := by
  unfold ray stripe
  rw [parity]
  by_cases a : h%2=1 <;> by_cases b : i%2=1
  · rw [decide_eq_true a,decide_eq_true b,decide_eq_false (by omega)] <;> rfl
  · rw [decide_eq_true a,decide_eq_false b,decide_eq_true (by omega)] <;> rfl
  · rw [decide_eq_false a,decide_eq_true b,decide_eq_true (by omega)] <;> rfl
  · rw [decide_eq_false a,decide_eq_false b,decide_eq_false (by omega)] <;> rfl

private theorem digit (h v i : Nat) : (2^h*(2*v+1)).testBit i=
    (if i<h then false else (2*v+1).testBit (i-h)) := by
  have one := Nat.testBit_two_pow_mul_add (2*v+1) (Nat.two_pow_pos h) i
  simpa only [Nat.add_zero,Nat.zero_testBit] using one

private theorem odd_bit (v : Nat) : (2*v+1).testBit 0=true :=
  Nat.mod_two_eq_one_iff_testBit_zero.mp (by omega)

private theorem stripe_first (b : Bool) (v l : Nat) (clock : Exact (3*v+offset b) l) :
    First (fun i => v.testBit i) (stripe b) l := by
  have pre := (prefix_divides b v l).mpr clock.1
  refine ⟨pre,?_⟩
  intro matchBit
  apply clock.2
  apply (prefix_divides b v (l+1)).mp
  intro i hi
  by_cases low : i<l
  · exact pre i low
  · rwa [show i=l by omega]

/-- For N=2^h*(2v+1), the cancelled threshold j=h stops at
h+1+v₂(3v+c). Here c=1 for odd h and c=2 for even h. -/
theorem coincident (h v l : Nat) (clock : Exact (3*v+offset (decide (h%2=1))) l) :
    Readout (2^h*(2*v+1)) h (h+1+l) := by
  apply (readout_iff_first _ _ _).mpr
  have stripeClock := stripe_first (decide (h%2=1)) v l clock
  have next (i : Nat) : (2*v+1).testBit (i+1)=v.testBit i := by
    rw [Nat.testBit_succ,show (2*v+1)/2=v by omega]
  have later (i : Nat) : (2^h*(2*v+1)).testBit (h+1+i)=v.testBit i := by
    rw [digit,if_neg (by omega),show h+1+i-h=i+1 by omega,next]
  constructor
  · intro i hi
    by_cases low : i<h
    · rw [digit,if_pos low,ray,decide_eq_false (by omega)]
    · by_cases same : i=h
      · subst i
        rw [digit,if_neg (Nat.lt_irrefl _),Nat.sub_self,odd_bit,ray,decide_eq_true (by omega)]
      · let z := i-(h+1)
        have eq : i=h+1+z := by dsimp only [z]; omega
        rw [eq,later,tail]
        exact stripeClock.1 z (by dsimp only [z]; omega)
  · rw [later,tail]
    exact stripeClock.2

private theorem independent (h v j : Nat) (different : j≠h) :
    Readout (2^h*(2*v+1)) j (min h j) := by
  apply (readout_iff_first _ _ _).mpr
  constructor
  · intro i low
    have ih : i<h := Nat.lt_of_lt_of_le low (Nat.min_le_left _ _)
    have ij : i<j := Nat.lt_of_lt_of_le low (Nat.min_le_right _ _)
    rw [digit,if_pos ih,ray,decide_eq_false (by omega)]
  · by_cases low : j<h
    · rw [Nat.min_eq_right (by omega),digit,if_pos low,ray,decide_eq_true (by omega)]
      decide
    · rw [Nat.min_eq_left (by omega),digit,if_neg (Nat.lt_irrefl _),Nat.sub_self,odd_bit,
        ray,decide_eq_false (by omega)]
      decide

/-- The full answer is computed from the odd quotient of the input N,
without iterating Rule 30 at all. -/
theorem index (h v l j k : Nat) (clock : Exact (3*v+offset (decide (h%2=1))) l) :
    Readout (2^h*(2*v+1)) j k ↔ k=(if j=h then h+1+l else min h j) := by
  have truth : Readout (2^h*(2*v+1)) j (if j=h then h+1+l else min h j) := by
    by_cases equal : j=h
    · subst j
      rw [if_pos rfl]
      exact coincident h v l clock
    · rw [if_neg equal]
      exact independent h v j equal
  constructor
  · intro other
    let a := if j=h then h+1+l else min h j
    change k=a
    by_cases before : k<a
    · exact False.elim (other.2 (truth.1 k before))
    · by_cases after : a<k
      · exact False.elim (truth.2 (other.1 a after))
      · omega
  · intro eq
    rw [eq]
    exact truth

private theorem split_odd (n : Nat) (positive : 0<n) : ∃ h v, n=2^h*(2*v+1) := by
  obtain ⟨h,⟨m,eq⟩,stop⟩ := exact_order_exists n positive
  have odd : m%2=1 := by
    by_cases good : m%2=1
    · exact good
    · apply False.elim
      apply stop
      refine ⟨m/2,?_⟩
      rw [eq,Nat.pow_succ,Nat.mul_assoc,show 2*(m/2)=m by omega]
  exact ⟨h,m/2,eq.trans (congrArg (fun z => 2^h*z) (by omega : m=2*(m/2)+1))⟩

/-- Complete short-run spatial/temporal classification using only the
release integer, two dyadic orders, and the eastern distance table. -/
theorem physical_index (d q : Nat) (short : d+1≤8) :
    ∃ h v l, W51.ForcedRunJump.burst d q=2^h*(2*v+1) ∧
      Exact (3*v+offset (decide (h%2=1))) l ∧
      ∀ D k, 0<D → (Occurs d q D k ↔ W51.ShortBlackDistanceLimit.DistanceSet (d+1) D ∧
        k=(if D-1=h then h+1+l else min h (D-1))) := by
  obtain ⟨h,v,form⟩ := split_odd _ (burst_positive d q)
  have off : 0<offset (decide (h%2=1)) := by
    cases decide (h%2=1) <;> decide
  obtain ⟨l,val⟩ := exact_order_exists (3*v+offset (decide (h%2=1))) (by omega)
  refine ⟨h,v,l,form,val,?_⟩
  intro D k positive
  have ref := joint_iff d q D k short positive
  rw [form] at ref
  exact ref.trans (and_congr_right (fun _ => index h v l (D-1) k val))

#print axioms evolves
#print axioms boundary
#print axioms window
#print axioms readout_iff_first
#print axioms coincident
#print axioms index
#print axioms physical_index
end W51.WhiteThresholdTemplate
