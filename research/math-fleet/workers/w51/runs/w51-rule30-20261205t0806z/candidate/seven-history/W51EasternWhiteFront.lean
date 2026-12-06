import W51ShortBlackRelease
import W51ForcedPhysicalRunPair

/-! During a white stretch a nearest eastern black advances toward the
white driver at one cell per tick, then remains at the adjacent site.
This is the front used in Condrey's and the sponsor's white-run
readout. The four/six/eight-tick restrictions in W51ShortBlackRelease
supply a finite list of possible arrival ages after a short black run. -/
namespace W51.EasternWhiteFront

open W51.SevenHistory W51.ShortBlackRelease W51.PhysicalBlackRun W51.PhysicalRunPair W51.ForcedPacked

private theorem next (s : Nat → Int → Bool) (ev : Evolves s) (T : Nat) (c : Int) (j : Nat)
    (white : s T c=false) (first : FirstEast s T c j) : FirstEast s (T+1) c (j-1) := by
  cases j with
  | zero =>
    refine ⟨fun i hi => by omega,?_⟩
    change s (T+1) (c+1)=true
    have on : s T (c+1)=true := first.2
    rw [ev,show c+1-1=c by omega,white,on] <;> rfl
  | succ j =>
    have left (i : Nat) (small : i≤j) : s T (c+((i+1 : Nat) : Int)-1)=false := by
      cases i with
      | zero => simpa using white
      | succ i =>
        rw [show c+((i+1+1 : Nat) : Int)-1=c+((i+1 : Nat) : Int) by omega]
        exact first.1 i (by omega)
    have right (i : Nat) : c+((i+1 : Nat) : Int)+1=c+((i+1+1 : Nat) : Int) := by omega
    change FirstEast s (T+1) c j
    constructor
    · intro i small
      rw [ev,left i (by omega),first.1 i (by omega),right,first.1 (i+1) (by omega)] <;> rfl
    · rw [ev,left j (by omega),first.1 j (by omega),right,first.2] <;> rfl

/-- Exact arrival time of a first eastern black under a white wall. -/
theorem trace (s : Nat → Int → Bool) (ev : Evolves s) (T : Nat) (c : Int) (j t : Nat)
    (first : FirstEast s T c j) (white : ∀ i, i<t → s (T+i) c=false) :
    s (T+t) (c+1)=decide (j≤t) := by
  have travels (u m : Nat) (U : Nat) (h : FirstEast s U c m)
      (wall : ∀ i, i<u → s (U+i) c=false) : FirstEast s (U+u) c (m-u) := by
    induction u generalizing m U with
    | zero => simpa only [Nat.add_zero,Nat.sub_zero] using h
    | succ u ih =>
      have one := next s ev U c m (wall 0 (by omega)) h
      have more := ih (m-1) (U+1) one (fun i hi => by
        rw [show U+1+i=U+(i+1) by omega]
        exact wall (i+1) (by omega))
      rwa [show U+1+u=U+(u+1) by omega,show m-1-u=m-(u+1) by omega] at more
  have now := travels t j T first white
  by_cases reached : j≤t
  · rw [decide_eq_true reached]
    rw [Nat.sub_eq_zero_of_le reached] at now
    exact now.2
  · rw [decide_eq_false reached]
    exact now.1 0 (by omega)

/-- After six black driver ticks, the white-run eastern readout is a
single step function with cut in {0,1,4,5,6,7,8,9,10}. The same cut
works at every subsequent white time, including the next transition. -/
theorem after_six (s : Nat → Int → Bool) (ev : Evolves s) (T : Nat) (c : Int)
    (black : ∀ u, u<6 → s (T+u) c=true) :
    ∃ j∈[0,1,4,5,6,7,8,9,10], ∀ t, (∀ i, i<t → s (T+6+i) c=false) →
      s (T+6+t) (c+1)=decide (j≤t) := by
  obtain ⟨j,mem,first⟩ := six s ev T c black
  exact ⟨j,mem,fun t wall => trace s ev (T+6) c j t first wall⟩

theorem after_eight (s : Nat → Int → Bool) (ev : Evolves s) (T : Nat) (c : Int)
    (black : ∀ u, u<8 → s (T+u) c=true) :
    ∃ j∈[0,1], ∀ t, (∀ i, i<t → s (T+8+i) c=false) →
      s (T+8+t) (c+1)=decide (j≤t) := by
  obtain ⟨j,mem,first⟩ := eight s ev T c black
  exact ⟨j,mem,fun t wall => trace s ev (T+8) c j t first wall⟩

/-- At a white center with finite western seed n and a nearest eastern
black at distance j+1, its exact next black time is obtained by
comparing the autonomous zero-driven western boundary with this
one-step signal. The western seed and distance are the only inputs. -/
theorem duration (s : Nat → Int → Bool) (ev : Evolves s) (T : Nat) (c : Int) (n j d : Nat)
    (init : ∀ i, west s T c 0 i=n.testBit i) (first : FirstEast s T c j)
    (off : s T c=false) :
    WhiteRun s T c d ↔
      (∀ t, t<d → cells (fun _ => false) n t 0=decide (j≤t)) ∧
        cells (fun _ => false) n d 0≠decide (j≤d) := by
  let w := drive s T c
  have rows_eq (t : Nat) (white : ∀ i, i<t → s (T+i) c=false) :
      rows w n t=rows (fun _ => false) n t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      change tick (s (T+t) c) (rows w n t)=tick false (rows (fun _ => false) n t)
      rw [white t (by omega),ih (fun i hi => white i (by omega))]
  have next_center (t : Nat) (prior : ∀ i, i<t → s (T+i) c=false) (white : s (T+t) c=false) :
      s (T+(t+1)) c=xor (cells (fun _ => false) n t 0) (decide (j≤t)) := by
    have left := west_rows s ev T c n init t 0
    change west s T c t 0=(rows w n t).testBit 0 at left
    rw [rows_eq t prior] at left
    have eastern := trace s ev T c j t first prior
    change s ((T+t)+1) c=_
    rw [ev,white,Bool.false_or,eastern]
    exact congrArg (fun bit => xor bit (decide (j≤t))) left
  constructor
  · intro run
    have prior (t : Nat) (ht : t≤d) := next_center t (fun i hi => run.1 i (by omega)) (run.1 t ht)
    constructor
    · intro t lt
      have eq := prior t (by omega)
      rw [run.1 (t+1) (by omega)] at eq
      cases a : cells (fun _ => false) n t 0 <;> cases b : decide (j≤t) <;> simp_all
    · have eq := prior d (Nat.le_refl _)
      rw [run.2] at eq
      cases a : cells (fun _ => false) n d 0 <;> cases b : decide (j≤d) <;> simp_all
  · rintro ⟨before,last⟩
    have path (t : Nat) (small : t≤d) : s (T+t) c=false := by
      induction t using Nat.strongRecOn with
      | ind t ih =>
        cases t with
        | zero => exact off
        | succ t =>
          have eq := next_center t (fun i hi => ih i (by omega) (by omega)) (ih t (by omega) (by omega))
          rw [before t (by omega)] at eq
          cases b : decide (j≤t) <;> simp_all
    refine ⟨path,?_⟩
    have eq := next_center d (fun i hi => path i (by omega)) (path d (Nat.le_refl _))
    cases a : cells (fun _ => false) n d 0 <;> cases b : decide (j≤d) <;> simp_all

#print axioms trace
#print axioms after_six
#print axioms after_eight
#print axioms duration
end W51.EasternWhiteFront
