import E19SupportCapacity
import E19SevenExisting
import SevenOrbitTable

/-! Word-aligned certificates for the twelve-point support. Each certificate
specifies an actual archived seven-line geometry and a permutation of its lines. -/
namespace E19TwelveOrbit
open E19Seven E19SevenExisting E19SupportCapacity

def rowOrder (word : Nat) :=
  (List.range 7).map fun i => (word / 64 / 8^i)%8

def Classified (cols : List Nat) : Prop :=
  ∃ rows ∈ independentModels, ∃ order : List Nat, order.Perm (List.range 7) ∧
    columnsOf (order.map (fun i => rows[i]!)) = 0 :: cols

def accepts (cols : List Nat) (word : Nat) : Bool :=
  let id := word%64
  let order := rowOrder word
  decide (id < independentModels.length ∧ order.mergeSort (· ≤ ·) = List.range 7 ∧
    columnsOf (order.map (fun i => (independentModels[id]!)[i]!)) = 0 :: cols)

theorem matches_sound (cols : List Nat) (word : Nat) (ok : accepts cols word = true) :
    Classified cols := by
  let id := word%64
  let order := rowOrder word
  change decide (id < independentModels.length ∧ order.mergeSort (· ≤ ·) = List.range 7 ∧
    columnsOf (order.map (fun i => (independentModels[id]!)[i]!)) = 0 :: cols) = true at ok
  obtain ⟨bound, sorted, same⟩ := of_decide_eq_true ok
  have mem : independentModels[id]! ∈ independentModels := by
    rw [getElem!_pos independentModels id bound]
    exact List.getElem_mem bound
  refine ⟨independentModels[id]!, mem, order, ?_, same⟩
  rw [← sorted]
  exact (List.mergeSort_perm order (· ≤ ·)).symm

def aligned : List (List Nat) → List Nat → Bool
  | [], [] => true
  | c::cs, w::ws => accepts c w && aligned cs ws
  | _, _ => false

theorem all_classified (cs : List (List Nat)) (words : List Nat)
    (ok : aligned cs words = true) : ∀ col ∈ cs, Classified col := by
  induction cs generalizing words with
  | nil => simp
  | cons c cs ih =>
    cases words with
    | nil => simp [aligned] at ok
    | cons w ws =>
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp ok
      intro col member
      rcases List.mem_cons.mp member with eq | m
      · subst col
        exact matches_sound c w h1
      · exact ih ws h2 col m

def forms (core : List Nat) :=
  (privateChoices (degrees core)).flatMap (classColumnsAt 12 core)

def CoreGood (core : List Nat) := ∀ cols ∈ forms core, Classified cols

theorem classify_from_cores (all : ∀ c ∈ cores, CoreGood c) {cols : List Nat}
    (found : cols ∈ sevenColumnsAt 12) : Classified cols := by
  obtain ⟨core,hc,member⟩ := List.mem_flatMap.mp found
  exact all core hc cols member

#print axioms matches_sound
#print axioms all_classified
#print axioms classify_from_cores
end E19TwelveOrbit
