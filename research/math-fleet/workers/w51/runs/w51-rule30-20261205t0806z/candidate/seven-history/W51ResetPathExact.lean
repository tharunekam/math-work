import W51MovingPairGrowth
import W51ResetLocality

/-! A path of abstract pair resets is realized by a single finite initial
profile when its retained width covers the accumulated waits and spatial shifts. -/
namespace W51.ResetPathExact
open W51.SevenHistory W51.BlackPairDelay W51.MovingPair W51.MovingPairGrowth

def Agree (k a b : Nat) : Prop := ∀ i, i<k → a.testBit i=b.testBit i

theorem mod_agree (k a : Nat) : Agree k (a%2^k) a := by
  intro i hi
  rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]

theorem agree_of_mod {k a b : Nat} (same : a%2^k=b%2^k) : Agree k a b := by
  intro i hi
  exact (mod_agree k a i hi).symm.trans
    ((congrArg (fun v : Nat => v.testBit i) same).trans (mod_agree k b i hi))

theorem mod_of_agree {k a b : Nat} (same : Agree k a b) : a%2^k=b%2^k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases inside : i<k
  · simp only [decide_eq_true inside,Bool.true_and]
    exact same i inside
  · simp [inside]

theorem delay_of_agree {a b : Nat} (same : Agree 7 a b) : delay a=delay b := by
  have eq : a%128=b%128 := mod_of_agree same
  exact (delay_mod a).trans ((congrArg delay eq).trans (delay_mod b).symm)

/-- A reset with waiting time d loses at most d+2 eastern cells. -/
theorem reset_precise (k a b : Nat) (clock : delay a=delay b)
    (same : Agree (k+delay a+2) a b) : Agree k (reset a) (reset b) := by
  intro i inside
  simp only [reset,Nat.testBit_shiftRight,←clock]
  exact W51.ResetLocality.bit 511 a b (k+delay a+2) (delay a) (2+i) same (by omega)

def Edge (w a b : Nat) : Prop := ∃ x, Agree w x a ∧ Agree w (reset x) b

def orbit (word : Nat) : Nat → Nat
  | 0 => word
  | i+1 => reset (orbit word i)

theorem orbit_edge (w word i : Nat) : Edge w (orbit word i) (orbit word (i+1)) :=
  ⟨orbit word i,fun _ _ => rfl,fun _ _ => rfl⟩

theorem orbit_shift (word j : Nat) : orbit (reset word) j=orbit word (j+1) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg reset ih

def footprint (u : Nat → Nat) : Nat → Nat
  | 0 => 7
  | n+1 => footprint (fun i => u (i+1)) n+delay (u 0)+2

theorem footprint_bounds (u : Nat → Nat) (n : Nat) : 7≤footprint u n ∧ footprint u n≤7+11*n := by
  induction n generalizing u with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ n ih =>
    have tail := ih (fun i => u (i+1))
    have lim := delay_le (u 0)
    rw [footprint]
    omega

/-- All n+1 labels of a path are realized by the same packed initial word. -/
theorem adaptive_realizes (n w word : Nat) (u : Nat → Nat) (wide : footprint u n≤w)
    (start : Agree (footprint u n) word (u 0))
    (edges : ∀ i, i<n → Edge w (u i) (u (i+1))) :
    ∀ j, j≤n → delay (orbit word j)=delay (u j) := by
  induction n generalizing u word with
  | zero =>
    intro j hj
    have zero : j=0 := by omega
    subst j
    exact delay_of_agree start
  | succ n ih =>
    let tail := fun i => u (i+1)
    have room : footprint u (n+1)=footprint tail n+delay (u 0)+2 := rfl
    have seven := (footprint_bounds tail n).1
    have first : delay word=delay (u 0) :=
      delay_of_agree (fun i hi => start i (by omega))
    obtain ⟨x,source,destination⟩ := edges 0 (by omega)
    have agreeInput : Agree (footprint tail n+delay word+2) word x := by
      intro i hi
      exact (start i (by omega)).trans (source i (by omega)).symm
    have sameDelay : delay word=delay x :=
      delay_of_agree (fun i hi => agreeInput i (by omega))
    have next := reset_precise (footprint tail n) word x sameDelay agreeInput
    have follow : Agree (footprint tail n) (reset word) (tail 0) := by
      intro i hi
      exact (next i hi).trans (destination i (by omega))
    have rest := ih (word := reset word) (u := tail) (by omega) follow
      (fun i hi => edges (i+1) (by omega))
    intro j hj
    cases j with
    | zero => exact first
    | succ j =>
      rw [←orbit_shift word j]
      exact rest j (by omega)

theorem realizes (n w word : Nat) (u : Nat → Nat) (wide : 7+11*n≤w)
    (start : Agree (7+11*n) word (u 0))
    (edges : ∀ i, i<n → Edge w (u i) (u (i+1))) :
    ∀ j, j≤n → delay (orbit word j)=delay (u j) := by
  have small := (footprint_bounds u n).2
  exact adaptive_realizes n w word u (Nat.le_trans small wide)
    (fun i hi => start i (Nat.lt_of_lt_of_le hi small)) edges

/-- Every predicate on the finite list of delays has the same truth value
when tested on all abstract paths or on all sufficiently wide finite words. -/
theorem finite_exact (n w : Nat) (wide : 7+11*n≤w) (test : (Fin (n+1) → Nat) → Prop) :
    (∀ u : Nat → Nat, (∀ i, i<n → Edge w (u i) (u (i+1))) →
      test (fun j => delay (u j.val))) ↔
    (∀ word : Fin (2^(7+11*n)), test (fun j => delay (orbit word.val j.val))) := by
  constructor
  · intro all word
    exact all (orbit word.val) (fun i _ => orbit_edge w word.val i)
  · intro all u edges
    let k := 7+11*n
    let word : Fin (2^k) := ⟨u 0%2^k,Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    have first : Agree (7+11*n) word.val (u 0) := mod_agree k (u 0)
    have trace := realizes n w word.val u wide first edges
    have same : (fun j : Fin (n+1) => delay (orbit word.val j.val))=
        (fun j : Fin (n+1) => delay (u j.val)) := by
      funext j
      exact trace j.val (by have := j.isLt; omega)
    exact same ▸ all word

def physicalState (w : Nat) (s : Nat → Int → Bool) (A : Nat) (c : Int) (j : Nat) : Nat :=
  snapshot w s (arrival s A c j) (c+2*(j : Int))

theorem physical_edge (w : Nat) (s : Nat → Int → Bool) (update : Evolves s)
    (A : Nat) (c : Int) (wall : ∀ t, A≤t → s t c=true) (j : Nat) :
    Edge w (physicalState w s A c j) (physicalState w s A c (j+1)) := by
  refine ⟨physicalState w s A c j,fun _ _ => rfl,agree_of_mod ?_⟩
  have next := next_prefix w s update (arrival s A c j) (c+2*(j : Int))
    (fun h _ => boundary s update A c wall j (arrival s A c j+h) (by omega))
  simpa only [physicalState,arrival,show c+2*(j : Int)+2=c+2*((j+1 : Nat) : Int) by omega]
    using next.symm

def initialProfile (s : Nat → Int → Bool) (A : Nat) (c : Int) (n : Nat) : Nat :=
  snapshot (7+11*n) s A c%2^(7+11*n)

theorem physical_delays (n : Nat) (s : Nat → Int → Bool) (update : Evolves s)
    (A : Nat) (c : Int) (wall : ∀ t, A≤t → s t c=true) (j : Nat) (before : j≤n) :
    delay (orbit (initialProfile s A c n) j)=delay (sample s (arrival s A c j) (c+2*(j : Int))) := by
  let w := 7+11*n
  have start : Agree (7+11*n) (initialProfile s A c n) (physicalState w s A c 0) := by
    simpa only [initialProfile,physicalState,arrival,Int.natCast_zero,Int.mul_zero,Int.add_zero]
      using mod_agree w (snapshot w s A c)
  have whole := realizes n w (initialProfile s A c n) (physicalState w s A c) (Nat.le_refl _)
    start (fun i _ => physical_edge w s update A c wall i) j before
  exact whole.trans (snapshot_delay w s _ _)

def elapsed (word : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => elapsed word j+delay (orbit word j)

theorem physical_arrival (n : Nat) (s : Nat → Int → Bool) (update : Evolves s)
    (A : Nat) (c : Int) (wall : ∀ t, A≤t → s t c=true) :
    arrival s A c (n+1)=A+elapsed (initialProfile s A c n) (n+1) := by
  have go (j : Nat) (before : j≤n+1) :
      arrival s A c j=A+elapsed (initialProfile s A c n) j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [arrival,elapsed,←physical_delays n s update A c wall j (by omega),ih (by omega),Nat.add_assoc]
  exact go (n+1) (Nat.le_refl _)

#print axioms mod_agree
#print axioms agree_of_mod
#print axioms mod_of_agree
#print axioms delay_of_agree
#print axioms orbit_shift
#print axioms reset_precise
#print axioms Edge
#print axioms orbit
#print axioms orbit_edge
#print axioms footprint
#print axioms footprint_bounds
#print axioms adaptive_realizes
#print axioms realizes
#print axioms finite_exact
#print axioms physical_edge
#print axioms physical_delays
#print axioms physical_arrival
end W51.ResetPathExact
