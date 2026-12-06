import W51FourteenStrip

/-! Finite row sets, certified transitions between them, and their
application to each physical right-hand strip under a prescribed word. -/
namespace W51.StripTemplates
open W51.SevenHistory W51.FourteenStrip

structure Code where
  size : Nat
  atIndex : Nat → Nat

def field (data i : Nat) : Nat := (data >>> (14*i))%2^14

def packed (n data : Nat) : Code := ⟨n,field data⟩
def full : Code := ⟨2^14,id⟩

def member (A : Code) (x : Nat) : Prop := ∃ i : Fin A.size, A.atIndex i.val=x

def moves (A B : Code) (color : Bool) : Prop :=
  ∀ x, member A x → ∀ exterior, member B (tick color exterior x)

def arrow (A B : Code) (color : Bool) (links i : Nat) : Prop :=
  let x := A.atIndex i
  let left := field links (2*i)
  let right := field links (2*i+1)
  left<B.size ∧ B.atIndex left=tick color false x ∧
    right<B.size ∧ B.atIndex right=tick color true x

instance (A B : Code) (color : Bool) (links i : Nat) : Decidable (arrow A B color links i) := by
  unfold arrow
  infer_instance

theorem join_checks (P : Nat → Prop) {start left right : Nat}
    (lo : ∀ i : Fin left, P (start+i.val))
    (hi : ∀ i : Fin right, P ((start+left)+i.val)) :
    ∀ i : Fin (left+right), P (start+i.val) := by
  intro i
  by_cases before : i.val<left
  · exact lo ⟨i.val,before⟩
  · let j : Fin right := ⟨i.val-left,by have := i.isLt; omega⟩
    have atPosition : (start+left)+j.val=start+i.val := by dsimp only [j]; omega
    rw [←atPosition]
    exact hi j

theorem verified_move (A B : Code) (color : Bool) (links : Nat)
    (all : ∀ i : Fin A.size, arrow A B color links i.val) : moves A B color := by
  rintro _ ⟨i,rfl⟩ outside
  have ok := all i
  cases outside with
  | false => exact ⟨⟨field links (2*i.val),ok.1⟩,ok.2.1⟩
  | true => exact ⟨⟨field links (2*i.val+1),ok.2.2.1⟩,ok.2.2.2⟩

def observes (A : Code) (b : Bool) : Prop := ∀ i : Fin A.size, (A.atIndex i).testBit 0=b

inductive Walk : Code → List Bool → Code → Prop where
  | nil (A : Code) : Walk A [] A
  | cons {A B C : Code} {c : Bool} {cs : List Bool} :
      moves A B c → Walk B cs C → Walk A (c::cs) C

def follows (s : Nat → Int → Bool) (t : Nat) : List Bool → Prop
  | [] => True
  | c::cs => s t 0=c ∧ follows s (t+1) cs

theorem actual {A B : Code} {cs : List Bool} (path : Walk A cs B)
    (s : Nat → Int → Bool) (update : Evolves s) (t : Nat)
    (first : member A (row s t)) (drive : follows s t cs) :
    member B (row s (t+cs.length)) := by
  induction path generalizing t with
  | nil A => exact first
  | @cons A B C c cs one more ih =>
    have next := one (row s t) first (s t 15)
    rw [←drive.1,←row_step s update t] at next
    have end_ := ih (t+1) next drive.2
    change member C (row s (t+(cs.length+1)))
    rwa [show t+(cs.length+1)=t+1+cs.length by omega]

def Forces (cs : List Bool) (b : Bool) : Prop :=
  ∀ s : Nat → Int → Bool, Evolves s → ∀ t, follows s t cs → s (t+cs.length) 1=b

theorem force_path {cs : List Bool} {B : Code} {b : Bool} (path : Walk full cs B)
    (readout : observes B b) : Forces cs b := by
  intro s update t drive
  have initial : member full (row s t) := ⟨⟨row s t,row_bound s t⟩,rfl⟩
  obtain ⟨i,same⟩ := actual path s update t initial drive
  exact (row_bit s (t+cs.length) 0 (by decide)).symm.trans
    ((congrArg (fun x : Nat => x.testBit 0) same).symm.trans (readout i))

def more : List Nat → List Bool
  | [] => []
  | r::rs => false::(List.replicate r true++more rs)

def word (first : Nat) (others : List Nat) : List Bool :=
  List.replicate first true++more others

theorem concat (s : Nat → Int → Bool) (t : Nat) (u v : List Bool)
    (first : follows s t u) (next : follows s (t+u.length) v) : follows s t (u++v) := by
  induction u generalizing t with
  | nil => exact next
  | cons c cs ih =>
    refine ⟨first.1,ih (t+1) first.2 ?_⟩
    simpa only [List.length_cons,show t+(cs.length+1)=t+1+cs.length by omega] using next

theorem all_black (s : Nat → Int → Bool) (t n : Nat) (dark : ∀ i, i<n → s (t+i) 0=true) :
    follows s t (List.replicate n true) := by
  induction n generalizing t with
  | zero => trivial
  | succ n ih =>
    rw [List.replicate_succ]
    refine ⟨by simpa using dark 0 (by omega),ih (t+1) ?_⟩
    intro i less
    simpa only [show t+1+i=t+(i+1) by omega] using dark (i+1) (by omega)

#print axioms join_checks
#print axioms verified_move
#print axioms actual
#print axioms force_path
#print axioms concat
#print axioms all_black
end W51.StripTemplates
