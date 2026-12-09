prelude
import AlignedSection

namespace Rule30SectionShoot
open Rule30DiagonalReturn (Profile step run)
open Rule30AlignedSection (impossible)

abbrev Letter := Bool × Bool
abbrev History := List Letter

def cell (p : Profile) (i : Nat) : Letter := (p.1 i,p.2 i)

def tick (l s : Letter) : Letter :=
  let a := s.1 ^^ (l.2 || l.1)
  (a,s.2 ^^ (a || l.2))

def history : Nat → Profile → Nat → History
  | 0,_,_ => []
  | t+1,p,i => cell p i :: history t (step p) i

def follow : History → Letter → Letter × History
  | [],s => (s,[])
  | l::ls,s =>
    let (last,rest) := follow ls (tick l s)
    (last,s::rest)

/-- Shoot a whole temporal column from its western history and initial cell. -/
theorem reconstruct (d : Nat) (p : Profile) (i : Nat) :
    follow (history d p i) (cell p (i+1)) =
      (cell (run d p) (i+1),history d p (i+1)) := by
  induction d generalizing p with
  | zero => rfl
  | succ d ih =>
    change (let (last,rest) := follow (history d (step p) i) (cell (step p) (i+1))
            (last,cell p (i+1)::rest))=_
    rw [ih]
    rfl

def extend (w : History) (b : Bool) : List History :=
  let (last,rest) := follow w (false,b)
  if last.1 then [] else [rest]

def next (w : List History) : List History :=
  (w.flatMap (fun s => extend s false ++ extend s true)).eraseDups

def layers (d : Nat) : Nat → List History
  | 0 => [List.replicate d (false,true)]
  | i+1 => next (layers d i)

private theorem boundary (p : Profile) (d : Nat) :
    history d p 0=List.replicate d (cell p 0) := by
  induction d generalizing p with
  | zero => rfl
  | succ d ih =>
    rw [history,ih,List.replicate_succ]
    rfl

/-- The list at width i contains every possible temporal history consistent with
white initial and terminal first tracks through i, regardless of the second row. -/
theorem contains (d : Nat) (v : Nat→Bool) (v0 : v 0=true) (i : Nat)
    (endpoints : ∀j,j≤i→(run d (fun _=>false,v)).1 j=false) :
    history d (fun _=>false,v) i ∈ layers d i := by
  induction i with
  | zero =>
    rw [boundary]
    simp [layers,cell,v0]
  | succ i ih =>
    let p : Profile := (fun _=>false,v)
    have old := ih (fun j hj=>endpoints j (by omega))
    have child : history d p (i+1) ∈ extend (history d p i) (v (i+1)) := by
      unfold extend
      change history d p (i+1) ∈ (let (last,rest) := follow (history d p i) (cell p (i+1))
                                   if last.1 then [] else [rest])
      rw [reconstruct]
      simp [cell,p,endpoints (i+1) (Nat.le_refl _)]
    apply List.mem_eraseDups.mpr
    apply List.mem_flatMap.mpr
    refine ⟨history d p i,old,?_⟩
    cases h : v (i+1) with
    | false =>
      rw [h] at child
      exact List.mem_append_left _ child
    | true =>
      rw [h] at child
      exact List.mem_append_right _ child

/-- An empty finite layer proves a return obstruction for every infinite input row. -/
theorem empty_implies_impossible (d k : Nat) (empty : layers d k=[]) : impossible k d := by
  intro v v0
  apply Classical.byContradiction
  intro neg
  have white (i : Nat) (h : i≤k) : (run d (fun _=>false,v)).1 i=false := by
    cases c : (run d (fun _=>false,v)).1 i
    · rfl
    · exact False.elim (neg ⟨i,h,c⟩)
  have present := contains d v v0 k white
  rw [empty] at present
  exact List.not_mem_nil present

end Rule30SectionShoot
#print axioms Rule30SectionShoot.reconstruct
#print axioms Rule30SectionShoot.contains
#print axioms Rule30SectionShoot.empty_implies_impossible
