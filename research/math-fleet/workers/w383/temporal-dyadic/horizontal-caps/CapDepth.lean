prelude
import HorizontalCaps

namespace Rule30CapDepth
open Rule30BlackWitness (Orbit Law)
open Rule30HorizontalCaps (White Cap)

noncomputable def cutoff (P : Nat→Prop) (n : Nat) : Nat := by
  classical
  exact Nat.rec 0 (fun i old=>if P i then i+1 else old) n

theorem cut_zero (P : Nat→Prop) : cutoff P 0=0:=rfl

theorem cut_yes (P : Nat→Prop) (n : Nat) (h:P n) : cutoff P (n+1)=n+1 := by
  classical
  change (if P n then n+1 else cutoff P n)=n+1
  rw [if_pos h]

theorem cut_no (P : Nat→Prop) (n : Nat) (h:¬P n) : cutoff P (n+1)=cutoff P n := by
  classical
  change (if P n then n+1 else cutoff P n)=cutoff P n
  rw [if_neg h]

theorem cut_le (P : Nat→Prop) (n : Nat) : cutoff P n≤n := by
  induction n with
  | zero => rw [cut_zero]; omega
  | succ n ih =>
    by_cases h:P n
    · rw [cut_yes P n h]
      omega
    · rw [cut_no P n h]
      omega

theorem cut_spec (P : Nat→Prop) (mono:∀i j,i≤j→P j→P i) (n i : Nat) (hi:i<n) :
    P i ↔ i<cutoff P n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases top:P n
    · rw [cut_yes P n top]
      exact ⟨fun _=>hi,fun _=>mono i n (by omega) top⟩
    · rw [cut_no P n top]
      by_cases lt:i<n
      · exact ih lt
      · have eq:i=n:=by omega
        have bound:=cut_le P n
        exact ⟨fun h=>False.elim (top (eq ▸ h)),fun h=>by omega⟩

theorem smaller (x : Orbit) (t : Nat) (z : Int) (i j : Nat) (h:i≤j) (cap:Cap x t z j) :
    Cap x t z i := by
  by_cases same:i=j
  · rwa [same]
  refine ⟨fun w lo hi=>cap.1 w (by omega) (by omega),?_⟩
  rw [cap.1 (z+(i:Int)) (by omega) (by omega)]
  rfl

/-- Extra height possible at an age is bounded by the negative extreme of the seed cone. -/
def LeftCone (x : Orbit) := ∀t (z:Int),z < -(t:Int) → x t z=false

noncomputable def depth (x : Orbit) (a : Nat) := cutoff (Cap x a 0) a

theorem cap_iff_lt (x : Orbit) (cone : LeftCone x) (a h : Nat) :
    Cap x a 0 h ↔ h<depth x a := by
  by_cases bound:h<a
  · exact cut_spec (Cap x a 0) (smaller x a 0) a h bound
  · have small:=cut_le (Cap x a 0) a
    constructor
    · intro cap
      have hit:=cap.1 (0-(h:Int)-1) (by omega) (by omega)
      have white:=cone a (0-(h:Int)-1) (by omega)
      exact False.elim (Bool.noConfusion (hit.symm.trans white))
    · intro bad
      change h<cutoff (Cap x a 0) a at bad
      omega

def Covers (K : Nat→Nat) (a t : Nat) := a<t ∧ t≤a+K a

theorem cover_white (x : Orbit) (law : Law x) (cone:LeftCone x) (a t : Nat)
    (h : Covers (depth x) a t) : x t 0=false := by
  obtain ⟨before,hi⟩:=h
  have cap:Cap x a 0 (t-a-1):=(cap_iff_lt x cone _ _).2 (by omega)
  have row : White x t 0 0 := (Rule30HorizontalCaps.alternatives x law t 0 0).2
    (Or.inr ⟨a,t-a-1,by omega,by simpa using cap⟩)
  exact row 0 (by omega) (by omega)

theorem white_partition (x : Orbit) (law : Law x) (cone:LeftCone x) (initial:x 0 0=true)
    (t : Nat) : x t 0=false ↔ ∃a, Covers (depth x) a t ∧
        ∀b,Covers (depth x) b t → b=a := by
  rw [Rule30HorizontalCaps.unique_source x law 0 initial t]
  constructor
  · rintro ⟨a,less,cap,unique⟩
    have dep:=(cap_iff_lt x cone a _).1 cap
    refine ⟨a,⟨less,by omega⟩,?_⟩
    rintro b ⟨before,hi⟩
    exact unique b before ((cap_iff_lt x cone b _).2 (by omega))
  · rintro ⟨a,⟨less,hi⟩,unique⟩
    refine ⟨a,less,(cap_iff_lt x cone a _).2 (by omega),?_⟩
    intro b before cap
    have dep:=(cap_iff_lt x cone b _).1 cap
    exact unique b ⟨before,by omega⟩

end Rule30CapDepth
#print axioms Rule30CapDepth.smaller
#print axioms Rule30CapDepth.cap_iff_lt
#print axioms Rule30CapDepth.cover_white
#print axioms Rule30CapDepth.white_partition
