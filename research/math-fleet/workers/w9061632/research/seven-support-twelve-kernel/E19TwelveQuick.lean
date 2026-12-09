import E19TwelveOrbit
import E19KernelSort

namespace E19TwelveOrbit
open E19Seven E19SupportCapacity E19SevenExisting

def rawColumns12 (rows : List Nat) :=
  (List.range 13).map fun p =>
    ((List.range rows.length).filter (fun i => rows[i]!.testBit p)).foldl (fun a i => a+2^i) 0

def quickAccept (cols : List Nat) (word : Nat) : Bool :=
  let id := word%64
  let order := rowOrder word
  decide (id < independentModels.length ∧ E19KernelSort.sort order = List.range 7 ∧
    E19KernelSort.sort (rawColumns12 (order.map (fun i => (independentModels[id]!)[i]!))) = 0 :: cols)

theorem quickAccept_eq (cols : List Nat) (word : Nat) :
    quickAccept cols word = accepts cols word := by
  have col (r : List Nat) : E19KernelSort.sort (rawColumns12 r) = columnsOf r :=
    E19KernelSort.sort_eq _
  apply Bool.eq_iff_iff.mpr
  simp only [quickAccept,accepts,decide_eq_true_eq]
  rw [col, E19KernelSort.sort_eq]


def quickPromote (core counts selected : List Nat) :=
  let moved := selected.foldl (fun xs m => (64+m)::xs.erase m) (baseSites core counts)
  E19KernelSort.sort (moved ++ List.replicate (outsideAt 12 core counts) 64)

theorem quickPromote_eq (core counts selected : List Nat) :
    quickPromote core counts selected = promotedAt 12 core counts selected :=
  E19KernelSort.sort_eq _

def quickClassColumns (core counts : List Nat) : List (List Nat) :=
  if (baseSites core counts).length ≤ 12 ∧ spentCost core counts + 2 ≤ 23 then
    (List.range 6).flatMap fun n =>
      let b := n + outsideAt 12 core counts
      if 3 ≤ b ∧ b ≤ 5 ∧ spentCost core counts + cost b ≤ 23 then
        (siteChoices (options core counts) 0 n).map (quickPromote core counts)
      else []
  else []

theorem quickClassColumns_eq (core counts : List Nat) :
    quickClassColumns core counts = classColumnsAt 12 core counts := by
  have functions : quickPromote core counts = promotedAt 12 core counts :=
    funext (quickPromote_eq core counts)
  simp only [quickClassColumns,classColumnsAt,functions]

def quickForms (core : List Nat) :=
  (privateChoices (degrees core)).flatMap (quickClassColumns core)

theorem quickForms_eq (core : List Nat) : quickForms core = forms core := by
  have functions : quickClassColumns core = classColumnsAt 12 core :=
    funext (quickClassColumns_eq core)
  simp only [quickForms,forms,functions]

def quickAligned : List (List Nat) → List Nat → Bool
  | [], [] => true
  | c::cs, w::ws => quickAccept c w && quickAligned cs ws
  | _, _ => false

theorem quickAligned_eq (cs : List (List Nat)) (ws : List Nat) :
    quickAligned cs ws = aligned cs ws := by
  induction cs generalizing ws with
  | nil => cases ws <;> rfl
  | cons c cs ih =>
    cases ws with
    | nil => rfl
    | cons w ws => simp only [quickAligned,aligned,quickAccept_eq,ih]

theorem core_of_verified (core words : List Nat)
    (h : quickAligned (quickForms core) words = true) : CoreGood core := by
  rw [quickAligned_eq,quickForms_eq] at h
  exact all_classified _ words h

#print axioms quickAccept_eq
#print axioms quickForms_eq
#print axioms core_of_verified
end E19TwelveOrbit
