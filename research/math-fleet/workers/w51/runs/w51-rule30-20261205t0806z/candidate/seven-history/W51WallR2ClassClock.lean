import W51WallDiagonalFuture
import W51WallR2Representatives
import W51ForcedPrefixes

/-! The black-time obstruction at arbitrary finite western width is
equivalent to liveness of a deterministic class update. Legal prefixes
generate a list of distinct diagonal classes. From the width onwards
there is no free western bit: parity of the phase word gives the
actual observation and the prescribed wall gives the next class. -/
namespace W51.WallR2ClassClock

open W51.WallCascade W51.ForcedHalf W51.ForcedPrefixes W51.WallDiagonal W51.WallDiagonalAutomaton
open W51.WallDiagonalReadout W51.WallDiagonalFuture W51.WallDiagonalPhysical
open W51.WallR2Representatives W51.WallHistoryTwins

def choicesAt (p q : Bool) : List Bool := if p then [!q] else [false,true]

private theorem law (p q b : Bool) : b∈choicesAt p q ↔ (p=true → b≠q) := by
  cases p <;> cases q <;> cases b <;> decide

def candidates (w : Nat → Bool) : Nat → List (List Pair)
  | 0 => [[]]
  | k+1 => ((candidates w k).flatMap (fun s =>
    (choicesAt (w k) (w (k+1))).map (fun b => appendHead s (w k,b)))).eraseDups

def fitting (w b : Nat → Bool) (k : Nat) := ∀ i, i<k → w i=true → b i≠w (i+1)
def tag (w b : Nat → Bool) (k : Nat) := diagonal k (layout w b k)

private theorem tag_succ (w b : Nat → Bool) (k : Nat) :
    tag w b (k+1)=appendHead (tag w b k) (w k,b k) :=
  head k (w k,b k) (layout w b k)

theorem all_classes (w : Nat → Bool) (k : Nat) (q : List Pair) :
    q∈candidates w k ↔ ∃ b : Nat → Bool, fitting w b k ∧ tag w b k=q := by
  induction k generalizing q with
  | zero =>
    constructor
    · intro h
      have e : q=[] := by simpa [candidates] using h
      exact ⟨fun _ => false,fun i hi => by omega,e.symm⟩
    · rintro ⟨b,_,rfl⟩
      simp [candidates,tag,diagonal]
  | succ k ih =>
    constructor
    · intro h
      obtain ⟨s,hs,child⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp h)
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp child
      obtain ⟨b,before,eq⟩ := (ih s).mp hs
      let c (i : Nat) := if i=k then x else b i
      have old : tag w c k=tag w b k := congrArg (diagonal k)
        (layout_congr w w c b k (fun _ _ => rfl) (fun i hi => if_neg (by omega)))
      refine ⟨c,?_,?_⟩
      · intro i hi on
        by_cases last : i=k
        · subst i
          simpa only [c,if_pos rfl] using (law (w k) (w (k+1)) x).mp hx on
        · change (if i=k then x else b i)≠_
          rw [if_neg last]
          exact before i (by omega) on
      · rw [tag_succ,old,eq]
        change appendHead s (w k,if k=k then x else b k)=_
        rw [if_pos rfl]
    · rintro ⟨b,valid,rfl⟩
      apply List.mem_eraseDups.mpr
      apply List.mem_flatMap.mpr
      refine ⟨tag w b k,(ih _).mpr ⟨b,fun i hi => valid i (by omega),rfl⟩,?_⟩
      apply List.mem_map.mpr
      exact ⟨b k,(law _ _ _).mpr (valid k (by omega)),(tag_succ w b k).symm⟩

def breaks (w : Nat → Bool) (k : Nat) (q : List Pair) :=
  ∃ d, w (k+d)=true ∧ parity (iterate w k q d)=w (k+d+1)

def ClassObstruction (w : Nat → Bool) :=
  ∀ k : Nat, ∀ q∈candidates w (k+1), breaks w (k+1) q

private theorem boundary_tag (w : Nat → Bool) (X : Nat → Nat → Bool) (k : Nat) :
    summary w X 0 0 k=tag w (fun t => X t 0) k := by
  unfold summary tag
  rw [boundary_stack]

theorem class_iff (w : Nat → Bool) :
    ClassObstruction w ↔ ∀ u : Nat → Bool, FiniteRow u → obstruction w u := by
  constructor
  · intro check u fin
    obtain ⟨k,white⟩ := fin
    classical
    apply Classical.byContradiction
    intro none
    let X := simulate w u
    let b := fun t => X t 0
    have fits : fitting w b (k+1) := fun i _ on eq => none ⟨i,on,eq⟩
    have inside := (all_classes w (k+1) (tag w b (k+1))).mpr ⟨b,fits,rfl⟩
    obtain ⟨d,on,hit⟩ := check k _ inside
    have read := (clock (simulate_evolves w u) k (fun j hj => white j (by omega)) d).2
    rw [boundary_tag] at read
    exact none ⟨k+1+d,on,read.trans hit⟩
  · intro finiteCheck k q member
    obtain ⟨b,valid,eq⟩ := (all_classes w (k+1) q).mp member
    let K := k+1
    let trace := fun i : Fin K => b i.val
    let u := pad (W51.ForcedPrefixes.decode w K trace)
    have finite (j : Nat) (hj : K≤j) : u j=false := by
      change (if h : j<K then _ else false)=_
      rw [dif_neg (by omega)]
    have obs (i : Nat) (hi : i<K) : simulate w u i 0=b i :=
      congrFun (encode_decode w K trace) ⟨i,hi⟩
    have qeq : summary w (simulate w u) 0 0 K=q := by
      rw [boundary_tag,← eq]
      apply congrArg (diagonal K)
      exact layout_congr _ _ _ _ K (fun _ _ => rfl) obs
    obtain ⟨t,on,hit⟩ := finiteCheck u ⟨K,finite⟩
    have after : K≤t := by
      by_cases h : t<K
      · exfalso
        exact valid t h on ((obs t h).symm.trans hit)
      · omega
    let d := t-K
    have index : K+d=t := by dsimp only [d]; omega
    have read := (clock (simulate_evolves w u) k finite d).2
    change simulate w u (K+d) 0=parity (iterate w K (summary w (simulate w u) 0 0 K) d) at read
    rw [qeq,index] at read
    exact ⟨d,index.symm ▸ on,by rw [show k+1+d+1=t+1 from congrArg (fun j => j+1) index]; exact read.symm.trans hit⟩

#print axioms all_classes
#print axioms class_iff
end W51.WallR2ClassClock
