module
prelude
public import ExplicitWindows
public import Init.Data.List.Nat.Range
import Init.ByCases
import Init.RCases
@[expose] public section
namespace SunA154258.ConsecutiveShifts.PrimeObstructions
open SunA154258.HardRectangle

def OddPrime (p : Nat) : Prop :=
  3 ≤ p ∧ p%2=1 ∧ ∀ d, 2 ≤ d → d < p → p%d ≠ 0

def primeCheck (p : Nat) : Bool :=
  3 ≤ p && p%2 == 1 && (List.range p).all (fun d => d < 2 || p%d != 0)

theorem primeCheck_iff (p : Nat) : primeCheck p = true ↔ OddPrime p := by
  simp only [primeCheck, Bool.and_eq_true_iff, decide_eq_true_eq, beq_iff_eq, OddPrime]
  constructor
  · intro ⟨⟨lo,odd⟩,all⟩
    refine ⟨lo,odd,?_⟩
    intro d hd lt
    have ok := (List.all_eq_true.mp all) d (List.mem_range.mpr lt)
    simpa only [decide_eq_false (Nat.not_lt_of_ge hd), Bool.false_or,bne_iff_ne] using ok
  · intro ⟨lo,odd,no⟩
    refine ⟨⟨lo,odd⟩,List.all_eq_true.mpr ?_⟩
    intro d mem
    by_cases hd : d < 2
    · simp [hd]
    · simp [hd, no d (by omega) (List.mem_range.mp mem)]

def certified (q : Nat) (ds keep : List Nat) : Bool :=
  (List.range q).all (fun a => ds.any (fun d => (a+d)%q == 0)) &&
  (List.range (q+1)).all (fun a => decide (a ∈ keep) || ds.any (fun d => !primeCheck (a+d)))

theorem restrict_base (q : Nat) (hq : 2 ≤ q) (ds keep : List Nat)
    (cert : certified q ds keep = true) (p : Nat) (each : ∀ d ∈ ds, OddPrime (p+d)) : p ∈ keep := by
  have hc := Bool.and_eq_true_iff.mp cert
  by_cases h : p ≤ q
  · have x := List.all_eq_true.mp hc.2 p (List.mem_range.mpr (by omega))
    rcases Bool.or_eq_true_iff.mp x with yes|bad
    · exact of_decide_eq_true yes
    · obtain ⟨d,mem,v⟩ := List.any_eq_true.mp bad
      have yes := (primeCheck_iff (p+d)).mpr (each d mem)
      simp [yes] at v
  · have x := List.all_eq_true.mp hc.1 (p%q) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
    obtain ⟨d,mem,v⟩ := List.any_eq_true.mp x
    have zero : ((p%q)+d)%q=0 := beq_iff_eq.mp v
    have add : (p+d)%q = ((p%q)+d)%q := by rw [Nat.add_mod p d,Nat.add_mod (p%q) d,Nat.mod_mod]
    exact False.elim ((each d mem).2.2 q hq (by omega) (add.trans zero))

structure Constraint where
  divisor : Nat
  offsets : List Nat
  possibleBases : List Nat

def Constraint.valid (x : Constraint) : Bool :=
  2 ≤ x.divisor && certified x.divisor x.offsets x.possibleBases

def constraints : List Constraint := [
  ⟨3,[0,2,4,6,42,48,98],[]⟩,
  ⟨3,[0,2,4,6,42,48,96],[]⟩,
  ⟨3,[0,50,52,64,82,96,130],[]⟩,
  ⟨3,[0,4,14,40,46,58,78],[]⟩,
  ⟨5,[0,6,12,42,48,54,86],[]⟩,
  ⟨5,[0,6,12,42,48,54,78],[5]⟩,
  ⟨3,[0,6,12,38,42,52,86],[]⟩,
  ⟨3,[0,6,12,42,54,68,106],[]⟩,
  ⟨5,[0,6,12,32,38,44,60],[]⟩,
  ⟨3,[0,6,12,44,50,58,90],[]⟩,
  ⟨3,[0,6,12,38,44,52,84],[]⟩,
  ⟨5,[0,64,66,70,96,102,108],[]⟩
]

theorem all_certified : constraints.all Constraint.valid = true := by decide +kernel

theorem all_base_restrictions (c : Constraint) (hc : c ∈ constraints) (p : Nat)
    (each : ∀ d ∈ c.offsets, OddPrime (p+d)) : p ∈ c.possibleBases := by
  have ok := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all_certified c hc)
  exact restrict_base c.divisor (of_decide_eq_true ok.1) c.offsets c.possibleBases ok.2 p each


#print axioms all_base_restrictions
end SunA154258.ConsecutiveShifts.PrimeObstructions
