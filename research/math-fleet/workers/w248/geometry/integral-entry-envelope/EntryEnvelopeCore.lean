prelude
import Init.Omega

namespace MO515077.EntryEnvelope

structure Pair where
  x : Nat
  y : Nat
  deriving DecidableEq, Inhabited

abbrev Le (u v : Pair) := u.x ≤ v.x ∧ u.y ≤ v.y

def operation (l : Bool) (p : Pair) : Pair :=
  if l then ⟨p.x+p.y,p.y⟩ else ⟨p.y,p.x⟩

theorem op_mono {p v : Pair} (l : Bool) (h : Le p v) :
    Le (operation l p) (operation l v) := by
  obtain ⟨hx,hy⟩ := h
  cases l <;> simp [operation, Le] <;> omega

def Reach : Nat → Pair → Prop
  | 0, p => p=⟨1,1⟩
  | k+1, p => ∃ v l, Reach k v ∧ p=operation l v

def ExactAt {m : Nat} (d : Nat) (U : Fin m → Pair) : Prop :=
  (∀ p, Reach d p → ∃ i, Le p (U i)) ∧ ∀ i, Reach d (U i)

abbrev DomTest {a b : Nat} (U : Fin a → Pair) (V : Fin b → Pair) :=
  ∀ i l, ∃ j, Le (operation l (U i)) (V j)
abbrev HitTest {a b : Nat} (U : Fin a → Pair) (V : Fin b → Pair) :=
  ∀ j, ∃ i l, operation l (U i)=V j

theorem advance {d a b : Nat} (U : Fin a → Pair) (V : Fin b → Pair)
    (prev : ExactAt d U) (dom : DomTest U V) (hit : HitTest U V) :
    ExactAt (d+1) V := by
  constructor
  · intro p hp
    obtain ⟨v,l,hv,rfl⟩ := hp
    obtain ⟨i,hi⟩ := prev.1 v hv
    obtain ⟨j,hj⟩ := dom i l
    have he := op_mono l hi
    exact ⟨j,Nat.le_trans he.1 hj.1,Nat.le_trans he.2 hj.2⟩
  · intro j
    obtain ⟨i,l,h⟩ := hit j
    exact ⟨U i,l,prev.2 i,h.symm⟩

def pell (a b : Nat) : Nat → Nat
  | 0 => a
  | 1 => b
  | n+2 => 3*pell a b (n+1)+pell a b n

theorem pell_mono {a b c d : Nat} (h : a ≤ c) (u : b ≤ d) :
    (t : Nat) → pell a b t ≤ pell c d t
  | 0 => h
  | 1 => u
  | n+2 => by
    have h1 := pell_mono h u (n+1)
    have h0 := pell_mono h u n
    change 3*pell a b (n+1)+pell a b n ≤ 3*pell c d (n+1)+pell c d n
    omega

theorem pell_add (a b c d : Nat) :
    (t : Nat) → pell (a+c) (b+d) t = pell a b t + pell c d t
  | 0 => rfl
  | 1 => rfl
  | n+2 => by
    have h1 := pell_add a b c d (n+1)
    have h0 := pell_add a b c d n
    change 3*pell (a+c) (b+d) (n+1)+pell (a+c) (b+d) n =
      (3*pell a b (n+1)+pell a b n)+(3*pell c d (n+1)+pell c d n)
    omega

theorem pell_shift (a b : Nat) :
    (t : Nat) → pell a b (t+1) = pell b (3*b+a) t
  | 0 => rfl
  | 1 => rfl
  | n+2 => by
    change 3*pell a b ((n+1)+1)+pell a b (n+1) =
      3*pell b (3*b+a) (n+1)+pell b (3*b+a) n
    rw [pell_shift a b (n+1), pell_shift a b n]

structure Slot where
  first : Pair
  second : Pair
  deriving DecidableEq, Inhabited

def value (s : Slot) (t : Nat) : Pair :=
  ⟨pell s.first.x s.second.x t,pell s.first.y s.second.y t⟩

def slotOp (l : Bool) (s : Slot) : Slot :=
  ⟨operation l s.first,operation l s.second⟩

def shift (s : Slot) : Slot :=
  ⟨s.second,⟨3*s.second.x+s.first.x,3*s.second.y+s.first.y⟩⟩

theorem slot_value (l : Bool) (s : Slot) (t : Nat) :
    value (slotOp l s) t = operation l (value s t) := by
  cases l <;> simp [slotOp,value,operation,pell_add]

theorem shift_value (s : Slot) (t : Nat) : value (shift s) t=value s (t+1) := by
  simp [shift,value,pell_shift]

abbrev SlotDom {a b : Nat} (U : Fin a → Slot) (V : Fin b → Slot) :=
  ∀ i l, ∃ j, Le (slotOp l (U i)).first (V j).first ∧ Le (slotOp l (U i)).second (V j).second
abbrev SlotHit {a b : Nat} (U : Fin a → Slot) (V : Fin b → Slot) :=
  ∀ j, ∃ i l, slotOp l (U i)=V j

theorem slot_advance {d a b : Nat} (U : Fin a → Slot) (V : Fin b → Slot)
    (t : Nat) (prev : ExactAt d (fun i => value (U i) t))
    (dom : SlotDom U V) (hit : SlotHit U V) :
    ExactAt (d+1) (fun j => value (V j) t) := by
  apply advance _ _ prev
  · intro i l
    obtain ⟨j,h₀,h₁⟩ := dom i l
    refine ⟨j,?_⟩
    rw [← slot_value]
    exact ⟨pell_mono h₀.1 h₁.1 t,pell_mono h₀.2 h₁.2 t⟩
  · intro j
    obtain ⟨i,l,h⟩ := hit j
    exact ⟨i,l,(slot_value l (U i) t).symm.trans (congrArg (fun s => value s t) h)⟩

def Maximum (d H : Nat) := (∀ p, Reach d p → p.x ≤ H ∧ p.y ≤ H) ∧ ∃ p, Reach d p ∧ p.x=H

theorem exact_max {d k : Nat} (U : Fin k → Slot) (i : Fin k) (t : Nat)
    (prev : ExactAt d (fun j => value (U j) t))
    (dom : ∀ j, (U j).first.x ≤ (U i).first.x ∧ (U j).second.x ≤ (U i).second.x ∧
      (U j).first.y ≤ (U i).first.x ∧ (U j).second.y ≤ (U i).second.x) :
    Maximum d (pell (U i).first.x (U i).second.x t) := by
  constructor
  · intro p hp
    obtain ⟨j,h⟩ := prev.1 p hp
    obtain ⟨a,b,c,e⟩ := dom j
    exact ⟨Nat.le_trans h.1 (pell_mono a b t),Nat.le_trans h.2 (pell_mono c e t)⟩
  · exact ⟨_,prev.2 i,rfl⟩

#print axioms advance
#print axioms slot_advance
#print axioms exact_max
end MO515077.EntryEnvelope
