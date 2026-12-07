prelude
import CapCounts

namespace Rule30CapBalance
open Rule30BlackWitness (Orbit Law)
open Rule30HorizontalCaps (White Cap)
open Rule30CapDepth (cutoff depth LeftCone)
open Rule30CapCounts (total whiteValue)

/-- The finite extremal black at each age bounds all centered white radii. -/
def Anchored (x : Orbit) := ∀t, x t (-(t:Int))=true

noncomputable def event (P : Prop) : Nat := by
  classical
  exact if P then 1 else 0

noncomputable def distance (x : Orbit) (t : Nat) := cutoff (White x t 0) t

private theorem ones (n : Nat) : total (fun _=>1) n=n := by
  induction n with
  | zero => rfl
  | succ n ih => change total (fun _=>1) n+1=n+1; rw [ih]

private theorem count_cut (P : Nat→Prop) (mono:∀i j,i≤j→P j→P i) (n : Nat) :
    total (fun i=>event (P i)) n=cutoff P n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change total (fun i=>event (P i)) n+event (P n)=_
    by_cases h:P n
    · rw [Rule30CapDepth.cut_yes P n h]
      have earlier:=Rule30CapCounts.congr_total (fun i=>event (P i)) (fun _=>1) n
        (fun i hi=>by simp [event,mono i n (by omega) h])
      rw [earlier,ones]
      simp [event,h]
    · rw [Rule30CapDepth.cut_no P n h,ih]
      simp [event,h]

private theorem zero_radius (x : Orbit) (t : Nat) (z : Int) :
    event (White x t z 0)=whiteValue (x t z) := by
  have eq : White x t z 0 ↔ x t z=false := by
    constructor
    · intro h
      exact h z (by omega) (by omega)
    · intro h i lo hi
      have same:i=z:=by omega
      rwa [same]
  cases h:x t z <;> simp [event,eq,h,whiteValue]

private theorem step_event (x : Orbit) (law : Law x) (t : Nat) (z : Int) (r : Nat) :
    event (White x (t+1) z r)=event (White x t z (r+1))+event (Cap x t z r) := by
  have dis : White x t z (r+1) → Cap x t z r → False := by
    intro white cap
    have w:=white (z-(r:Int)-1) (by omega) (by omega)
    have b:=cap.1 (z-(r:Int)-1) (by omega) (by omega)
    exact Bool.noConfusion (w.symm.trans b)
  by_cases h:White x t z (r+1) <;> by_cases k:Cap x t z r <;>
    simp [event,Rule30HorizontalCaps.one_step x law t z r,h,k] <;> exact False.elim (dis h k)

private theorem shift (f : Nat→Nat) (n : Nat) :
    total (fun r=>f (r+1)) n+f 0=total f n+f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (total (fun r=>f (r+1)) n+f (n+1))+f 0=(total f n+f n)+f (n+1)
    omega

theorem finite_radius (x : Orbit) (law : Law x) (t : Nat) (z : Int) (L : Nat) :
    total (fun r=>event (White x (t+1) z r)) L+whiteValue (x t z)=
      total (fun r=>event (White x t z r)) L+event (White x t z L)+
      total (fun r=>event (Cap x t z r)) L := by
  have first:=Rule30CapCounts.congr_total (fun r=>event (White x (t+1) z r))
    (fun r=>event (White x t z (r+1))+event (Cap x t z r)) L
    (fun r _=>step_event x law t z r)
  rw [first,Rule30CapCounts.total_add,←zero_radius x t z]
  have h:=shift (fun r=>event (White x t z r)) L
  omega

private theorem mono_white (x : Orbit) (t : Nat) (i j : Nat) (h:i≤j) (w:White x t 0 j) :
    White x t 0 i := fun v lo hi=>w v (by omega) (by omega)

theorem distance_spec (x : Orbit) (anchor:Anchored x) (t r : Nat) :
    White x t 0 r ↔ r<distance x t := by
  by_cases h:r<t
  · exact Rule30CapDepth.cut_spec _ (mono_white x t) _ _ h
  · have small:=Rule30CapDepth.cut_le (White x t 0) t
    constructor
    · intro w
      exact False.elim (Bool.noConfusion ((anchor t).symm.trans (w (-(t:Int)) (by omega) (by omega))))
    · intro bad
      change r<cutoff (White x t 0) t at bad
      omega

/-- At every individual age, spatial black cap depth differs from the white center bit
by the forward difference of the actual distance to the closest black site. -/
theorem local_balance (x : Orbit) (law : Law x) (cone : LeftCone x) (anchor:Anchored x) (t : Nat) :
    distance x (t+1)+whiteValue (x t 0)=distance x t+depth x t := by
  have black_bound : ¬Cap x t 0 t := by
    intro cap
    have w:=cone t (0-(t:Int)-1) (by omega)
    have b:=cap.1 (0-(t:Int)-1) (by omega) (by omega)
    exact Bool.noConfusion (w.symm.trans b)
  have w_bound (r : Nat) (hr:t≤r) : ¬White x t 0 r := by
    intro w
    exact Bool.noConfusion ((anchor t).symm.trans (w (-(t:Int)) (by omega) (by omega)))
  have h:=finite_radius x law t 0 (t+1)
  rw [count_cut _ (mono_white x (t+1)),count_cut _ (mono_white x t),
      count_cut _ (Rule30CapDepth.smaller x t 0),Rule30CapDepth.cut_no _ t (w_bound t (by omega)),
      Rule30CapDepth.cut_no _ t black_bound] at h
  have gone : event (White x t 0 (t+1))=0 := by simp [event,w_bound (t+1) (by omega)]
  rw [gone,Nat.add_zero] at h
  exact h

theorem prefix_balance (x : Orbit) (law : Law x) (cone : LeftCone x) (anchor:Anchored x)
    (n : Nat) : total (depth x) n=total (fun t=>whiteValue (x t 0)) n+distance x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change total (depth x) n+depth x n=
      (total (fun t=>whiteValue (x t 0)) n+whiteValue (x n 0))+distance x (n+1)
    have h:=local_balance x law cone anchor n
    omega

end Rule30CapBalance
#print axioms Rule30CapBalance.finite_radius
#print axioms Rule30CapBalance.distance_spec
#print axioms Rule30CapBalance.local_balance
#print axioms Rule30CapBalance.prefix_balance
