prelude
import ControlCommutator
import PhysicalANF

namespace Rule30Control

local infixl:65 " ⊻ " => Bool.xor

def All {α : Type} (p : α → Prop) (l : List α) : Prop := ∀ x, x ∈ l → p x

private theorem all_append {α : Type} {p : α → Prop} : ∀ {a b : List α},
    All p a → All p b → All p (a++b)
  | [], _, _, hb => hb
  | x::xs,b,ha,hb => by
    intro z hz
    cases hz with
    | head => exact ha _ (.head _)
    | tail _ ht => exact all_append (fun v hv => ha v (.tail _ hv)) hb z ht

private theorem all_map {α β : Type} {p : α → Prop} {q : β → Prop}
    (f : α → β) (hf : ∀ x, p x → q (f x)) : ∀ l, All p l → All q (l.map f)
  | [], _ => by intro z hz; cases hz
  | x::xs, ha => by
    intro z hz
    cases hz with
    | head => exact hf x (ha _ (.head _))
    | tail _ ht => exact all_map f hf xs (fun v hv => ha v (.tail _ hv)) z ht

theorem word_append (l r : List Gate) (x : Input) :
    word (l++r) x = word l (word r x) := by
  induction l with
  | nil => rfl
  | cons g l ih => exact congrArg (lowerShear g.offset g.support) ih

def elevate (g : Gate) : Gate := ⟨g.offset+1,g.support⟩

private theorem input_eta (x : Input) : prepend (x 0) (tail x) = x := by
  funext j; cases j <;> rfl

theorem elevated (gates : List Gate) (x : Input) :
    word (gates.map elevate) x = prepend (x 0) (word gates (tail x)) := by
  induction gates with
  | nil => exact (input_eta x).symm
  | cons g gs ih =>
    change lowerShear (g.offset+1) g.support (word (gs.map elevate) x) = _
    rw [ih]
    rfl

def rootGate (m : Support) : Gate := ⟨0,m⟩

private theorem xororder (a b c : Bool) : (a ⊻ c) ⊻ b = a ⊻ (b ⊻ c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem root_polynomial (ms : List Support) (x : Input) :
    word (ms.map rootGate) x = prepend (x 0 ⊻ valueList ms (tail x)) (tail x) := by
  induction ms with
  | nil =>
    have h : x 0 ⊻ false = x 0 := by cases x 0 <;> rfl
    change x = prepend (x 0 ⊻ false) (tail x)
    rw [h,input_eta]
  | cons m ms ih =>
    change lowerShear 0 m (word (ms.map rootGate) x) = _
    rw [ih]
    exact congrArg (fun b => prepend b (tail x)) (xororder _ _ _)

def normal : Nat → (Input → Input) → Prop
  | 0, f => f = id
  | n+1, f => ∃ lower : Input → Input, ∃ ms : List Support, normal n lower ∧
      All (fun m => m.length=n ∧ legal m) ms ∧
      f = fun x => prepend (x 0 ⊻ valueList ms (tail x)) (lower (tail x))

/-- Every legal triangular normal form acts as an actual composition of
elementary permissible shears on input rows of arbitrary width. -/
theorem represents_legal_normal : ∀ (w : Nat) (f : Input → Input),
    normal w f → ∃ gs : List Gate, All (Gate.valid w) gs ∧ word gs=f
  | 0,f,h => by
    refine ⟨[],?_,h.symm⟩
    intro g hg
    cases hg
  | n+1,f,h => by
    obtain ⟨lower,ms,hl,hm,eq⟩ := h
    obtain ⟨l,lv,lf⟩ := represents_legal_normal n lower hl
    refine ⟨(l.map elevate) ++ (ms.map rootGate),?_,?_⟩
    · apply all_append
      · refine all_map (p:=Gate.valid n) (q:=Gate.valid (n+1)) elevate ?_ l lv
        intro g hg
        exact ⟨by change g.offset+1+1+g.support.length=n+1; have := hg.1; omega,hg.2⟩
      · refine all_map (p:=fun m : Support => m.length=n ∧ legal m) (q:=Gate.valid (n+1)) rootGate ?_ ms hm
        intro m h
        exact ⟨by change 0+1+m.length=n+1; have := h.1; omega,h.2⟩
    · funext x
      rw [word_append,elevated,root_polynomial,lf,eq]
      rfl

#print axioms elevated
#print axioms root_polynomial
#print axioms represents_legal_normal

end Rule30Control
