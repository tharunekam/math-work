import PrefixSemantics

/-! An explicit 138-cell coloring containing eleven reds and avoiding both forbidden progressions. -/

namespace Green17Sharp138
open Green17Prefix204

def red : List Nat := [16,33,38,55,62,71,84,88,93,107,122]
def color (i : Nat) := decide (i∈red)

def noTriple := red.all fun a => red.all fun b => if a<b then !(color (b+(b-a))) else true
/-- Each five-bit digit records an index of a red position in the relevant blue progression. -/
def witnessCode : Nat → Nat
  | 1 => 141489413278972296839605603481646097338157122506152031926520196227428760847513909210069082472952044664770478744262354325170209867192765788840119296074831536917178800814368995922065904
  | 2 => 140976747180251044815962342036591285357264986859701514407232244753697924566794974962631905662156865302296156409755588954972980028283555971915651041309554613768
  | 3 => 545325990098231567006556602071050160307322087577244033105206713001052349243359219827321080304913083206228845664232817940885836841431211
  | 4 => 382842695565214962329592689500959140550284546684708350403186392884288157799917441244979331422223642654523434244
  | 5 => 68005212991439097527708596258491231593388644815939957333375951470191279993693101305963
  | 6 => 270417702440808227721248974721496122576072606497815707789728046
  | 7 => 385900960559160626220343868895734696268
  | 8 => 106863461317762
  | _ => 0

def witness (d a : Nat) := ((witnessCode d) >>> (5*a)) % 32

def cover (d : Nat) := (List.range (138-16*d)).all fun a =>
  decide (witness d a<17) && color (a+witness d a*d)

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
  simp [lt] at both
  rw [show a+d+d=a+2*d by omega,hi] at both
  contradiction

theorem hit (a d : Nat) (pos : 0<d) (within : a+16*d<138) :
    ∃ t : Nat, t<17 ∧ color (a+t*d)=true := by
  have options : d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=8 := by omega
  have good : cover d=true := by
    rcases options with h | h | h | h | h | h | h | h <;> subst d <;>
      first | exact cover1 | exact cover2 | exact cover3 | exact cover4 |
        exact cover5 | exact cover6 | exact cover7 | exact cover8
  have row := List.all_eq_true.mp good a (List.mem_range.mpr (by omega))
  change (decide (witness d a<17) && color (a+witness d a*d))=true at row
  have pair := Bool.and_eq_true_iff.mp row
  exact ⟨witness d a,of_decide_eq_true pair.1,pair.2⟩

theorem sharp_witness :
    ∃ f : Nat → Bool, count f 0 138=11 ∧
    (∀ a d, 0<d → a+2*d<138 → f a=true → f (a+d)=true → f (a+2*d)=true → False) ∧
    (∀ a d, 0<d → a+16*d<138 → ∃ t : Nat, t<17 ∧ f (a+t*d)=true) :=
  ⟨color,count_eleven,free,hit⟩

#print axioms sharp_witness
end Green17Sharp138
