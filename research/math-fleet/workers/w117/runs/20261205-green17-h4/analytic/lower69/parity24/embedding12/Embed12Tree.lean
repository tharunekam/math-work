import Embed12Rules

/-! A small ordinary kernel checker for trees with two geometric contradiction leaves. -/
namespace Green17Embed12.TreeCertificate

structure Board where
  red : Nat
  blue : Nat

def put (b : Board) (i : Nat) (c : Bool) : Board :=
  if c then ⟨b.red ||| 2^i,b.blue⟩ else ⟨b.red,b.blue ||| 2^i⟩

structure Agrees (f : Nat → Bool) (b : Board) : Prop where
  red : ∀ i : Nat, b.red.testBit i=true → f i=true
  blue : ∀ i : Nat, b.blue.testBit i=true → f i=false

theorem put_agrees {f : Nat → Bool} {b : Board} (old : Agrees f b) {i : Nat} {c : Bool}
    (color : f i=c) : Agrees f (put b i c) := by
  cases c with
  | false =>
    refine ⟨old.red,?_⟩
    intro x hit
    have which : b.blue.testBit x=true ∨ i=x := by
      simpa [put,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true] using hit
    rcases which with present|eqn
    · exact old.blue x present
    · subst x; exact color
  | true =>
    refine ⟨?_,old.blue⟩
    intro x hit
    have which : b.red.testBit x=true ∨ i=x := by
      simpa [put,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true] using hit
    rcases which with present|eqn
    · exact old.red x present
    · subst x; exact color

def initial (p : List Nat) : Nat → Board
  | 0 => ⟨0,0⟩
  | n+1 => put (initial p n) (2*n) (decide (n∈p))

theorem initial_agrees (p : List Nat) (f : Nat → Bool) (fixed : Pinned f p) (n : Nat) (hn : n≤139) :
    Agrees f (initial p n) := by
  induction n with
  | zero => constructor <;> intro i h <;> simp [initial] at h
  | succ n ih =>
    exact put_agrees (ih (by omega)) (fixed n (by omega))

inductive Tree where
  | red (a d : Nat)
  | blue (a d : Nat)
  | split (i : Nat) (ifFalse ifTrue : Tree)

def check (b : Board) : Tree → Bool
  | .red a d => decide (0<d ∧ a+2*d<278) && b.red.testBit a && b.red.testBit (a+d) && b.red.testBit (a+2*d)
  | .blue a d => decide (0<d ∧ a+16*d<278) && (List.range 17).all (fun j => b.blue.testBit (a+j*d))
  | .split i l r => check (put b i false) l && check (put b i true) r

theorem sound (f : Nat → Bool) (model : Coloring f) (t : Tree) (b : Board)
    (good : Agrees f b) (accepted : check b t=true) : False := by
  induction t generalizing b with
  | red a d =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at accepted
    rcases accepted with ⟨⟨⟨⟨pos,room⟩,x⟩,y⟩,z⟩
    exact model.free a d pos room (good.red _ x) (good.red _ y) (good.red _ z)
  | blue a d =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at accepted
    obtain ⟨⟨pos,room⟩,blues⟩ := accepted
    obtain ⟨j,lim,red⟩ := model.hit a d pos room
    rw [good.blue _ (blues j (List.mem_range.mpr lim))] at red
    contradiction
  | split i l r il ir =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp accepted
    cases color : f i with
    | false => exact il _ (put_agrees good color) left
    | true => exact ir _ (put_agrees good color) right

theorem exclude (points : List Nat) (t : Tree) (checked : check (initial points 139) t=true)
    (f : Nat → Bool) (m : Coloring f) (fixed : Pinned f points) : False :=
  sound f m t _ (initial_agrees points f fixed 139 (by decide)) checked

#print axioms exclude
end Green17Embed12.TreeCertificate
