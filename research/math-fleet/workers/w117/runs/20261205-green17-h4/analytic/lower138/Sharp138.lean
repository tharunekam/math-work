import PrefixSemantics

/-! An explicit 138-cell coloring containing eleven reds and avoiding both forbidden progressions. -/

namespace Green17Sharp138
open Green17Prefix204

def red : List Nat := [16,33,38,55,62,71,84,88,93,107,122]
def color (i : Nat) := decide (i∈red)

def noTriple := red.all fun a => red.all fun b => if a<b then !(color (b+(b-a))) else true
def cover (d : Nat) := (List.range (138-16*d)).all fun a =>
  (List.range 17).any fun t => color (a+t*d)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem noTriple_checked : noTriple=true := by decide +kernel
theorem cover1 : cover 1=true := by decide +kernel
theorem cover2 : cover 2=true := by decide +kernel
theorem cover3 : cover 3=true := by decide +kernel
theorem cover4 : cover 4=true := by decide +kernel
theorem cover5 : cover 5=true := by decide +kernel
theorem cover6 : cover 6=true := by decide +kernel
theorem cover7 : cover 7=true := by decide +kernel
theorem cover8 : cover 8=true := by decide +kernel
theorem count_eleven : count color 0 138=11 := by decide +kernel

theorem free (a d : Nat) (pos : 0<d) (_ : a+2*d<138)
    (lo : color a=true) (mid : color (a+d)=true) (hi : color (a+2*d)=true) : False := by
  have one := List.all_eq_true.mp noTriple_checked a (of_decide_eq_true lo)
  have both := List.all_eq_true.mp one (a+d) (of_decide_eq_true mid)
  have lt : a<a+d := by omega
  have ident : a+d+(a+d-a)=a+2*d := by omega
  simp [lt,ident,hi] at both

theorem hit (a d : Nat) (pos : 0<d) (within : a+16*d<138) :
    ∃ t : Nat, t<17 ∧ color (a+t*d)=true := by
  have options : d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=8 := by omega
  have good : cover d=true := by
    rcases options with h | h | h | h | h | h | h | h <;> subst d <;>
      first | exact cover1 | exact cover2 | exact cover3 | exact cover4 |
        exact cover5 | exact cover6 | exact cover7 | exact cover8
  have row := List.all_eq_true.mp good a (List.mem_range.mpr (by omega))
  obtain ⟨t,member,bit⟩ := List.any_eq_true.mp row
  exact ⟨t,List.mem_range.mp member,bit⟩

theorem sharp_witness :
    ∃ f : Nat → Bool, count f 0 138=11 ∧
    (∀ a d, 0<d → a+2*d<138 → f a=true → f (a+d)=true → f (a+2*d)=true → False) ∧
    (∀ a d, 0<d → a+16*d<138 → ∃ t : Nat, t<17 ∧ f (a+t*d)=true) :=
  ⟨color,count_eleven,free,hit⟩

#print axioms sharp_witness
end Green17Sharp138
