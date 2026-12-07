prelude
import Init.Omega
import Init.Data.List.Lemmas
import Init.Data.List.Range
import Init.Data.Int.Basic

/-! Integer verification of the finite parameters in the seven prime matching programs. -/
namespace W388CriticalPrograms

structure Program where
  lower : Nat
  upper : Nat
  cost : Nat
  slopes : List Int
  deriving Repr, DecidableEq

def programs : List Program := [
  ⟨5, 11, 1, [5,-5]⟩,
  ⟨15, 19, 2, [15,5,-15]⟩,
  ⟨20, 29, 3, [20,10,-10,-20]⟩,
  ⟨35, 41, 5, [35,25,5,-5,-25,-35]⟩,
  ⟨45, 50, 6, [45,35,15,5,-15,-25,-45]⟩,
  ⟨50, 59, 6, [50,40,20,10,-10,-20,-40,-50]⟩,
  ⟨59, 61, 7, [50,40,20,10,-10,-20,-40,-50]⟩]

def kept : List Nat := [2,3,7,13,17,23,37,43,47,53]

def dangerous (m : Nat) : List Nat :=
  (List.range m).filter fun c => c%5 != 0 && kept.all (fun p => c%p != 0)

theorem exact_cofactors :
    dangerous 61 = [1,11,19,29,31,41,59] ∧
    programs.all (fun r => (dangerous r.upper).length == r.cost) = true := by decide

def validShape (r : Program) : Bool :=
  let ds := r.slopes
  ds.all (fun d =>
    (d-ds.head!).tmod 10 == 0 && d.natAbs ≤ r.lower && r.upper ≤ 11*d.natAbs) &&
  ds.all (fun d => 12600%d.natAbs == 0) &&
  ([3,7] : List Nat).all fun q => (List.range q).any fun a =>
    ds.all fun d => (Int.ofNat a + (d-ds.head!).tdiv 10) % Int.ofNat q != 0

theorem exact_local_admissibility : programs.all validShape = true := by decide

def cuts (r : Program) : List (Nat × Nat) :=
  r.slopes.flatMap fun c => [(c.natAbs,r.lower),(c.natAbs,r.upper)]

def targetLoad (positive : Bool) (n d : Nat) : Nat :=
  (programs.map fun r => (r.slopes.map fun c =>
    if (decide (0 < c) == positive) && r.lower*n ≤ c.natAbs*d && c.natAbs*d < r.upper*n
    then 25200/c.natAbs else 0).sum).sum

def peak (positive : Bool) : Nat :=
  ((programs.flatMap cuts).map fun v => targetLoad positive v.1 v.2).foldl max 0

theorem exact_target_peaks : peak true = 9764 ∧ peak false = 9764 := by
  set_option maxRecDepth 20000 in decide

/-- Internal target rows can repair both private losses and exterior holes. The
overlap counts a prime that is selected as payer and targeted by a different
payer. Its original row is unavailable, and its own prime site is already safe. -/
theorem repair_budget (internal external holes damaged free used overlap : Nat)
    (available : internal = free + overlap) (privateSites : damaged = used + overlap)
    (outside : external ≤ holes) (net : holes + damaged ≤ internal + external) :
    used + (holes - external) ≤ free := by omega

#print axioms exact_cofactors
#print axioms exact_local_admissibility
#print axioms exact_target_peaks
#print axioms repair_budget

end W388CriticalPrograms
