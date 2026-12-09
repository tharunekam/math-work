prelude
import Init.Data.List.Pairwise
import LegalMaskDistinct
import MeasuredNormalForm

namespace Rule30MaskCount

open Rule30Control (Support Input Observation legal law value readANF valueList)
local infixl:65 " ⊻ " => Bool.xor

theorem read_distinct_sum (m : Support) : ∀ ms : List Support, ms.Nodup →
    (∀ v, v∈ms → v.length=m.length) →
    readANF m (valueList ms) = decide (m∈ms)
  | [],_,_ => Rule30Control.read_zero m
  | z::zs,.cons sep ht,h => by
    have hw := h z (.head _)
    change readANF m (fun x => value z x ⊻ valueList zs x)=_
    rw [Rule30Control.read_add,Rule30Control.read_monomial _ _ hw.symm,
      read_distinct_sum m zs ht (fun t hh => h t (.tail _ hh))]
    by_cases eq : m=z
    · subst z
      have no : m∉zs := fun hm => sep m hm rfl
      simp [no]
    · simp [eq]

def selected (w : Nat) (c : Support → Bool) : List Support := (legalMasks w).filter c

theorem selected_law (w : Nat) (c : Support → Bool) : law w (selected w c) := by
  intro s hs
  exact (legal_members w s).mp (List.mem_filter.mp hs).1

theorem read_selected (w : Nat) (c : Support → Bool) (s : Support)
    (hs : s.length=w) (hl : legal s) :
    readANF s (valueList (selected w c)) = c s := by
  have mem := (legal_members w s).mpr ⟨hs,hl⟩
  have dist : (selected w c).Nodup := List.Nodup.sublist List.filter_sublist (legal_distinct w)
  rw [read_distinct_sum s _ dist (fun t hm => ((selected_law w c) t hm).1.trans hs.symm)]
  cases val : c s <;> simp [selected,mem,val]

theorem independent_legal_coefficients (w : Nat) (c d : Support → Bool) :
    valueList (selected w c) = valueList (selected w d) ↔
    ∀ s, s.length=w → legal s → c s=d s := by
  constructor
  · intro h s hs hl
    rw [←read_selected w c s hs hl,←read_selected w d s hs hl,h]
  · intro h
    have eq : ∀ ls : List Support, (∀ s, s∈ls → s.length=w ∧ legal s) →
        ls.filter c=ls.filter d := by
      intro ls
      induction ls with
      | nil => intro _; rfl
      | cons x xs ih =>
        intro hh
        have head := hh x (.head _)
        have tail := ih (fun v hv => hh v (.tail _ hv))
        simp only [List.filter_cons,h x head.1 head.2,tail]
    exact congrArg valueList (eq (legalMasks w) (fun s hs => (legal_members w s).mp hs))

#print axioms read_distinct_sum
#print axioms read_selected
#print axioms independent_legal_coefficients

end Rule30MaskCount
