prelude
import PhysicalGateNecessity
import PhysicalStrip

namespace Rule30PhysicalMask

open Rule30Control (Input Gate All normal word action pack unpack prepend tail)
open Rule30PhysicalStrip (rowPrefix evolve evolve_prefix)
open Rule30Character (Row Signal trajectory)
local infixl:65 " ⊻ " => Bool.xor

private theorem ptr (x : Input) : prepend (x 0) (tail x)=x := by funext i; cases i <;> rfl

theorem prefix_graft : ∀ (w : Nat) (a : Row) (x : Input),
    rowPrefix w (graft w a x) = pack w x
  | 0,_,_ => rfl
  | w+1,a,x => by
    have hc := graft_succ w a (x 0) (tail x)
    rw [ptr] at hc
    change (rowPrefix w (graft (w+1) a x),graft (w+1) a x w) = (pack w (tail x),x 0)
    rw [hc,prefix_graft]
    simp [graft,write]

private theorem write_zero (w : Nat) : write (fun _ => false) w false=(fun _ => false) := by
  funext i
  simp [write]

theorem top_split (w : Nat) (p q : Signal) (n : Nat) (x : Input) :
    trajectory p q (graft (w+1) (fun _ => false) x) n w =
      x 0 ⊻ trajectory p q (graft w (fun _ => false) (tail x)) n w := by
  have hc := graft_succ w (fun _ => false) (x 0) (tail x)
  rw [ptr] at hc
  rw [hc]
  cases hx : x 0 with
  | false => rw [write_zero]; cases trajectory p q (graft w (fun _ => false) (tail x)) n w <;> rfl
  | true =>
    rw [←graft_flip,write_zero,Rule30Character.own_bit]
    cases trajectory p q (graft w (fun _ => false) (tail x)) n w <;> rfl

def drivenMap (p q : Signal) (n : Nat) : Nat → Input → Input
  | 0,x => x
  | w+1,x => prepend (trajectory p q (graft (w+1) (fun _ => false) x) n w)
       (drivenMap p q n w (tail x))

theorem driven_is_normal (r m : Nat) (p q : Signal) : ∀ w, w≤2*2^r →
    normal w (drivenMap p q (2^r*m) w)
  | 0,_ => rfl
  | w+1,hw => by
    obtain ⟨ms,hl,he⟩ := physical_legal_polynomial w r m (by omega) p q (fun _ => false)
    refine ⟨drivenMap p q (2^r*m) w,ms,driven_is_normal r m p q w (by omega),hl,?_⟩
    funext x
    change prepend (trajectory p q (graft (w+1) (fun _ => false) x) _ w) _ = _
    rw [top_split,he]

theorem driven_pack (p q : Signal) (n : Nat) : ∀ (w : Nat) (x : Input),
    pack w (drivenMap p q n w x)=evolve p q w (pack w x) n
  | 0,x => by
    rw [←prefix_graft 0 (fun _ => false) x,evolve_prefix]
    rfl
  | w+1,x => by
    have hh := prefix_graft (w+1) (fun _ => false) x
    have hl : rowPrefix w (graft (w+1) (fun _ => false) x)=pack w (tail x) := congrArg Prod.fst hh
    rw [←hh,evolve_prefix]
    change (pack w (drivenMap p q n w (tail x)), _) = (rowPrefix w (trajectory p q (graft (w+1) (fun _ => false) x) n), _)
    rw [driven_pack,←hl,evolve_prefix]
    rfl

/-- Every time-dependent western boundary realization at a normalized time
acts on the actual finite strip by a word of legal monomial shears. -/
theorem all_driven_maps_are_legal (r m w : Nat) (hw : w≤2*2^r) (p q : Signal) :
    ∃ gs : List Gate, All (Gate.valid w) gs ∧ ∀ x,
      evolve p q w x (2^r*m)=action w (word gs) x := by
  obtain ⟨gs,hg,he⟩ := Rule30Control.represents_legal_normal w _ (driven_is_normal r m p q w hw)
  refine ⟨gs,hg,?_⟩
  intro x
  rw [he]
  change evolve p q w x _ = pack w (drivenMap p q _ w (unpack w x))
  rw [driven_pack,Rule30Control.pack_unpack]

#print axioms top_split
#print axioms driven_is_normal
#print axioms driven_pack
#print axioms all_driven_maps_are_legal

end Rule30PhysicalMask
