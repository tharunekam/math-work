import W51MovingPairGrowth

/-! Two extra eastern bits obstruct a consecutive pair of edges in
the four-edge twenty-bit extremal cycle. This argument applies to all
physical black-wall trajectories and uses no weighted certificate. -/

namespace W51.SharpForbidden
open W51.SevenHistory W51.MovingPair W51.MovingPairGrowth

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem enters : ∀ hi : Fin 8192,
    let x := 978515+1048576*hi.val
    reset x%1048576=537004 → reset x%4194304=1585580 := by decide +kernel

private theorem exits : ∀ hi : Fin 8192,
    let x := 537004+1048576*hi.val
    reset x%1048576=672563 → x%4194304=3682732 := by decide +kernel

theorem incompatible (a b c : Nat) (ha : a<8589934592) (hb : b<8589934592)
    (start : a%1048576=978515) (mid : b%1048576=537004)
    (last : c%1048576=672563) (ab : b%4194304=reset a%4194304)
    (bc : c%4194304=reset b%4194304) : False := by
  have aform : 978515+1048576*(a/1048576)=a := by omega
  have bform : 537004+1048576*(b/1048576)=b := by omega
  have e := enters ⟨a/1048576,by omega⟩
  change reset (978515+1048576*(a/1048576))%1048576=537004 →
    reset (978515+1048576*(a/1048576))%4194304=1585580 at e
  rw [aform] at e
  have x := exits ⟨b/1048576,by omega⟩
  change reset (537004+1048576*(b/1048576))%1048576=672563 →
    (537004+1048576*(b/1048576))%4194304=3682732 at x
  rw [bform] at x
  have divides : 1048576 ∣ (4194304 : Nat) := ⟨4,by decide⟩
  have low {x y : Nat} (eq : x%4194304=y%4194304) : x%1048576=y%1048576 := by
    have reduced := congrArg (fun z : Nat => z%1048576) eq
    simpa only [Nat.mod_mod_of_dvd _ divides] using reduced
  have ablow := (low ab).symm.trans mid
  have bclow := (low bc).symm.trans last
  have v := e ablow
  have w := x bclow
  omega

def state (s : Nat → Int → Bool) (A : Nat) (c : Int) (n : Nat) : Nat :=
  snapshot 22 s (arrival s A c n) (c+2*(n : Int))

private theorem step (s : Nat → Int → Bool) (update : Evolves s)
    (A : Nat) (c : Int) (wall : ∀ t, A≤t → s t c=true) (n : Nat) :
    state s A c (n+1)%4194304=reset (state s A c n)%4194304 := by
  have move := next_prefix 22 s update (arrival s A c n) (c+2*(n : Int))
    (fun h _ => boundary s update A c wall n (arrival s A c n+h) (by omega))
  rw [show c+2*(n : Int)+2=c+2*((n+1 : Nat) : Int) by omega] at move
  exact move

theorem physical (s : Nat → Int → Bool) (update : Evolves s)
    (A : Nat) (c : Int) (wall : ∀ t, A≤t → s t c=true) (n : Nat)
    (start : state s A c n%1048576=978515)
    (mid : state s A c (n+1)%1048576=537004) :
    state s A c (n+2)%1048576≠672563 := by
  intro last
  have bounded (k : Nat) : state s A c k<8589934592 :=
    packed_bound (fun j => s (arrival s A c k) ((c+2*(k : Int))+((j+1 : Nat) : Int))) 33 0
  exact incompatible _ _ _ (bounded n) (bounded (n+1)) start mid last
    (step s update A c wall n) (step s update A c wall (n+1))

#print axioms incompatible
#print axioms state
#print axioms physical
end W51.SharpForbidden
