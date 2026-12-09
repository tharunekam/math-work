prelude
import SectionShoot

namespace Rule30PackedShoot
open Rule30SectionShoot (Letter History cell tick history)
open Rule30DiagonalReturn (Profile run step)
open Rule30AlignedSection (impossible)

def digit (s : Letter) : Nat := (if s.1 then 1 else 0)+(if s.2 then 2 else 0)
def pack : History → Nat
  | [] => 0
  | s::ss => digit s+4*pack ss

def update (l s : Nat) : Nat :=
  if l=0 then (4-s)%4 else if l=1 then (s+3)%4 else (3-s)%4

private theorem transition (l s : Letter) : update (digit l) (digit s)=digit (tick l s) := by
  rcases l with ⟨a,b⟩;rcases s with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem digit_lt (s : Letter) : digit s<4 := by
  rcases s with ⟨a,b⟩;cases a <;> cases b <;> decide

def shoot : Nat → Nat → Nat → Nat × Nat
  | 0,_,s => (s,0)
  | d+1,w,s =>
    let (last,tail) := shoot d (w/4) (update (w%4) s)
    (last,s+4*tail)

/-- Evaluate the temporal history of the next site in base four. The least
significant digit holds the two cells at the beginning of the interval. -/
theorem reconstruct (d : Nat) (p : Profile) (i : Nat) :
    shoot d (pack (history d p i)) (digit (cell p (i+1))) =
      (digit (cell (run d p) (i+1)),pack (history d p (i+1))) := by
  induction d generalizing p with
  | zero => rfl
  | succ d ih =>
    have hd:=digit_lt (cell p i)
    have div:(digit (cell p i)+4*pack (history d (step p) i))/4=pack (history d (step p) i):=by omega
    have mod:(digit (cell p i)+4*pack (history d (step p) i))%4=digit (cell p i):=by omega
    simp only [history,pack,shoot,div,mod,transition]
    change (let (last,tail) := shoot d (pack (history d (step p) i)) (digit (cell (step p) (i+1)))
            (last,digit (cell p (i+1))+4*tail))=_
    rw [ih];rfl

def base : Nat→Nat
  | 0=>0
  | d+1=>2+4*base d

def extend (d w s : Nat) : List Nat :=
  let (last,w') := shoot d w s
  if last%2=0 then [w'] else []

def next (d : Nat) (ws : List Nat) : List Nat :=
  (ws.flatMap (fun w => extend d w 0 ++ extend d w 2)).eraseDups

def layers (d : Nat) : Nat → List Nat
  | 0=>[base d]
  | i+1=>next d (layers d i)

private theorem boundary (d : Nat) (p : Profile) (h : cell p 0=(false,true)) :
    pack (history d p 0)=base d := by
  induction d generalizing p with
  | zero=>rfl
  | succ d ih=>
    simp only [history,pack,base,h]
    rw [ih (step p) h];rfl

theorem contains (d : Nat) (v : Nat→Bool) (v0 : v 0=true) (i : Nat)
    (white : ∀j,j≤i→(run d (fun _=>false,v)).1 j=false) :
    pack (history d (fun _=>false,v) i)∈layers d i := by
  induction i with
  | zero=>
    rw [boundary d _ (by simp [cell,v0])]
    simp [layers]
  | succ i ih=>
    let p : Profile := (fun _=>false,v)
    have old:=ih (fun j hj=>white j (by omega))
    have parity:digit (cell (run d p) (i+1))%2=0:=by
      have first:(cell (run d p) (i+1)).1=false:=white (i+1) (Nat.le_refl _)
      unfold digit
      rw [first]
      cases (cell (run d p) (i+1)).2 <;> decide
    have c: pack (history d p (i+1))∈extend d (pack (history d p i)) (digit (cell p (i+1))) := by
      simp only [extend,reconstruct,parity,if_pos,List.mem_singleton]
    apply List.mem_eraseDups.mpr
    apply List.mem_flatMap.mpr
    refine ⟨pack (history d p i),old,?_⟩
    cases h:v (i+1) with
    | false=>
      have e:digit (cell p (i+1))=0:=by simp [p,cell,digit,h]
      rw [e] at c
      exact List.mem_append_left _ c
    | true=>
      have e:digit (cell p (i+1))=2:=by simp [p,cell,digit,h]
      rw [e] at c
      exact List.mem_append_right _ c

theorem empty_implies_impossible (d k : Nat) (empty : layers d k=[]) : impossible k d := by
  intro v hv
  apply Classical.byContradiction
  intro neg
  have white (j : Nat) (hj : j≤k) : (run d (fun _=>false,v)).1 j=false := by
    cases h : (run d (fun _=>false,v)).1 j
    · rfl
    · exact False.elim (neg ⟨j,hj,h⟩)
  have c:=contains d v hv k white
  rw [empty] at c
  exact List.not_mem_nil c

end Rule30PackedShoot
#print axioms Rule30PackedShoot.reconstruct
#print axioms Rule30PackedShoot.contains
#print axioms Rule30PackedShoot.empty_implies_impossible
