prelude
import LegalNormalForms

namespace Rule30Control

local infixl:65 " ⊻ " => Bool.xor

def law (w : Nat) (l : List Support) : Prop := All (fun m => m.length=w ∧ legal m) l

private theorem xor_assoc' (a b c : Bool) : ((a ⊻ b) ⊻ c) = a ⊻ (b ⊻ c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem list_append (l r : List Support) (a : Input) :
    valueList (l++r) a = valueList l a ⊻ valueList r a := by
  induction l with
  | nil => change valueList r a = false ⊻ valueList r a; cases valueList r a <;> rfl
  | cons m ms ih =>
    change value m a ⊻ valueList (ms++r) a = _
    rw [ih]
    exact (xor_assoc' _ _ _).symm

def pullTerm (m : Support) (g : Gate) : List Support :=
  match impact m g.offset g.support with
  | none => [m]
  | some u => [m,u]

def pull (g : Gate) : List Support → List Support
  | [] => []
  | m::ms => pullTerm m g ++ pull g ms

private theorem agreeTerm (g : Gate) (m : Support)
    (hw : g.offset+1+g.support.length=m.length) (a : Input) :
    valueList (pullTerm m g) a = value m (lowerShear g.offset g.support a) := by
  have h := impact_semantics m g.offset g.support hw a
  cases eq : impact m g.offset g.support with
  | none =>
    rw [eq] at h
    change value m (lowerShear g.offset g.support a) ⊻ value m a = false at h
    simp only [pullTerm,eq,valueList]
    cases p : value m (lowerShear g.offset g.support a) <;> cases q : value m a <;> simp_all
  | some u =>
    rw [eq] at h
    change value m (lowerShear g.offset g.support a) ⊻ value m a = value u a at h
    simp only [pullTerm,eq,valueList]
    cases p : value m (lowerShear g.offset g.support a) <;> cases q : value m a <;> simp_all

theorem pull_value (w : Nat) (g : Gate) (hg : g.valid w) : ∀ ms,
    law w ms → ∀ x, valueList (pull g ms) x = valueList ms (lowerShear g.offset g.support x)
  | [], _, _ => rfl
  | m::ms,hm,x => by
    have ha := hm m (.head _)
    rw [pull,list_append,agreeTerm g m (hg.1.trans ha.1.symm),pull_value w g hg ms
      (fun v hv => hm _ (.tail _ hv))]
    rfl

theorem pull_legal (w : Nat) (g : Gate) (hg : g.valid w) : ∀ ms, law w ms → law w (pull g ms)
  | [], h => h
  | m::ms,h => by
    have ha := h m (.head _)
    have hh := hg.1.trans ha.1.symm
    have ht := pull_legal w g hg ms (fun v hv => h _ (.tail _ hv))
    cases he : impact m g.offset g.support with
    | none =>
      intro z hz
      simp only [pull,pullTerm,he,List.cons_append,List.nil_append] at hz
      cases hz with
      | head => exact ha
      | tail _ hv => exact ht z hv
    | some u =>
      have hc := impact_changes m g.offset g.support u hh hg.2 he
      intro z hz
      simp only [pull,pullTerm,he,List.cons_append,List.nil_append] at hz
      cases hz with
      | head => exact ha
      | tail _ h2 => cases h2 with
        | head => exact ⟨(change_length m u hc).symm.trans ha.1,stable m u hc ha.2⟩
        | tail _ hv => exact ht z hv

theorem invariant_polynomial (w : Nat) (g : Gate) (hg : g.valid w) :
    ∀ ms, law w ms → readANF (alternating true w) (fun x => valueList ms (lowerShear g.offset g.support x)) =
      readANF (alternating true w) (valueList ms)
  | [], _ => rfl
  | m::ms,hm => by
    have ha := hm m (.head _)
    have he := alternating_invariant_basis m g.offset g.support (hg.1.trans ha.1.symm) ha.2 hg.2
    rw [ha.1] at he
    change readANF _ (fun x => value m (lowerShear g.offset g.support x) ⊻ valueList ms (lowerShear g.offset g.support x)) =
      readANF _ (fun x => value m x ⊻ valueList ms x)
    rw [read_add,read_add,he,invariant_polynomial w g hg ms (fun v hv => hm _ (.tail _ hv))]

theorem invariant_word (w : Nat) : ∀ (gs : List Gate), All (Gate.valid w) gs →
    ∀ ms, law w ms → readANF (alternating true w) (fun x => valueList ms (word gs x)) =
      readANF (alternating true w) (valueList ms)
  | [],_,_,_ => rfl
  | g::gs,hg,ms,hm => by
    have hv := hg g (.head _)
    have eq := pull_value w g hv ms hm
    have left : (fun x => valueList ms (word (g::gs) x)) =
      (fun x => valueList (pull g ms) (word gs x)) := funext fun x => (eq _).symm
    have right : valueList (pull g ms) = (fun x => valueList ms (lowerShear g.offset g.support x)) := funext eq
    rw [left,invariant_word w gs (fun v h => hg _ (.tail _ h)) (pull g ms) (pull_legal w g hv ms hm),
      right,invariant_polynomial w g hv ms hm]

#print axioms pull_value
#print axioms pull_legal
#print axioms invariant_polynomial
#print axioms invariant_word

end Rule30Control
