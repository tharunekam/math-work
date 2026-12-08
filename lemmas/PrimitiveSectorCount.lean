import ReciprocalFiveRotation
import Init.Data.List.Perm
import Init.Data.List.FinRange

/-! Disjoint finite forest counting for the three primitive Euler windows. -/
namespace Erdos1052.PrimitiveSectorCount

open ReciprocalFiveRotation

inductive Kind where
  | unshifted | five | inverseFive
  deriving DecidableEq

/-- A chosen representative labels an anchored sector. The four allowed labels
correspond to the four known components outside the tree of 5. -/
structure Sector where
  kind : Kind
  B : Nat
  r : Nat
  vertices : List Nat
  anchor : Option (Fin 4)

def mass (v : Nat → Nat) (xs : List Nat) : Nat := (xs.map v).sum

def Fits (v : Nat → Nat) (s : Sector) : Prop :=
  let n := mass v s.vertices
  match s.kind with
  | .unshifted => 0 < n ∧ Window 1 1 s.B n s.r
  | .five => Window 5 1 s.B n s.r
  | .inverseFive => Window 1 5 s.B n s.r

def mediumOrStrong : Kind → Bool
  | .inverseFive => false
  | _ => true

def strong : Kind → Bool
  | .unshifted => true
  | _ => false

def count (select : Kind → Bool) : List Sector → Nat
  | [] => 0
  | s :: rows => (if select s.kind then 1 else 0) + count select rows

private def freeCount (select : Kind → Bool) : List Sector → Nat
  | [] => 0
  | s :: rows => (if s.anchor.isNone && select s.kind then 1 else 0) + freeCount select rows

private theorem count_le (select : Kind → Bool) (rows : List Sector) :
    count select rows ≤ freeCount select rows + (rows.filterMap Sector.anchor).length := by
  induction rows with
  | nil => simp [count,freeCount]
  | cons s rows ih =>
    cases a : s.anchor <;> cases k : select s.kind <;>
      simp [count,freeCount,a,k] at * <;> omega

private theorem mass_cons (v : Nat → Nat) (a : Nat) (xs : List Nat) :
    mass v (a::xs) = v a + mass v xs := by simp [mass]

private theorem mass_append (v : Nat → Nat) (x y : List Nat) :
    mass v (x++y) = mass v x + mass v y := by simp [mass]

/-- Nonnegative valuation can be charged on a subset with no repeated vertices. -/
theorem mass_subset (v : Nat → Nat) {xs ys : List Nat} (d : xs.Nodup) (sub : xs ⊆ ys) :
    mass v xs ≤ mass v ys := by
  induction xs generalizing ys with
  | nil => simp [mass]
  | cons a xs ih =>
    obtain ⟨notMem,tail⟩ := List.nodup_cons.mp d
    have ays := sub List.mem_cons_self
    have eqn := ((List.perm_cons_erase ays).map v).sum_nat
    have subset : xs ⊆ ys.erase a := by
      intro b mem
      have ne : b ≠ a := by intro e; cases e; exact notMem mem
      exact (List.mem_erase_of_ne ne).2 (sub (List.mem_cons_of_mem _ mem))
    have smaller := ih tail subset
    change mass v ys = v a + mass v (ys.erase a) at eqn
    rw [mass_cons,eqn]
    omega

private theorem anchors_distinct (rep : Fin 4 → Nat) (rows : List Sector)
    (represented : ∀ s ∈ rows, ∀ i, s.anchor = some i → rep i ∈ s.vertices)
    (unique : (rows.flatMap Sector.vertices).Nodup) : (rows.filterMap Sector.anchor).Nodup := by
  induction rows with
  | nil => simp
  | cons s rows ih =>
    have whole := List.nodup_append.mp (List.flatMap_cons ▸ unique)
    have repTail : ∀ t ∈ rows, ∀ i, t.anchor = some i → rep i ∈ t.vertices :=
      fun t mem => represented t (List.mem_cons_of_mem s mem)
    have tail := ih repTail whole.2.1
    cases eqn : s.anchor with
    | none => simpa [eqn] using tail
    | some i =>
      simp only [List.filterMap_cons, eqn, List.nodup_cons]
      refine ⟨?_,tail⟩
      intro twice
      obtain ⟨t, tm, label⟩ := List.mem_filterMap.mp twice
      have one := represented s List.mem_cons_self i eqn
      have two := repTail t tm i label
      exact whole.2.2 _ one _ (List.mem_flatMap.mpr ⟨t,tm,two⟩) rfl

private theorem free_mass (v : Nat → Nat) (rows : List Sector)
    (good : ∀ s ∈ rows, s.anchor = none → Fits v s) :
    2009*freeCount (fun _ => true) rows + 804807*freeCount mediumOrStrong rows +
      240833*freeCount strong rows ≤ mass v (rows.flatMap Sector.vertices) := by
  induction rows with
  | nil => simp [mass,freeCount]
  | cons s rows ih =>
    have tail := ih (fun t mem => good t (List.mem_cons_of_mem s mem))
    rw [List.flatMap_cons, mass_append]
    cases a : s.anchor with
    | some i =>
      simp only [freeCount,a,Option.isNone, Bool.false_and, Bool.false_eq_true, if_false, Nat.zero_add]
      omega
    | none =>
      have w := good s List.mem_cons_self a
      cases k : s.kind with
      | unshifted =>
        simp only [Fits,k] at w
        have charge := ReciprocalFiveRotation.unshifted w.1 w.2
        simp [freeCount,a,k,mediumOrStrong,strong]
        omega
      | five =>
        simp only [Fits,k] at w
        have charge := ReciprocalFiveRotation.five w
        simp [freeCount,a,k,mediumOrStrong,strong]
        omega
      | inverseFive =>
        simp only [Fits,k] at w
        have charge := ReciprocalFiveRotation.inverseFive w
        simp [freeCount,a,k,mediumOrStrong,strong]
        omega

/-- Charge the three minimum exponents to disjoint vertex sets in the binary
forest. An anchored sector contains its assigned component representative.
The upper limit of four lost sectors is deduced from these hypotheses. -/
theorem forest_bound (v : Nat → Nat) (rows : List Sector) (allVertices : List Nat)
    (rep : Fin 4 → Nat)
    (represented : ∀ s ∈ rows, ∀ i, s.anchor = some i → rep i ∈ s.vertices)
    (unique : (rows.flatMap Sector.vertices).Nodup)
    (subset : rows.flatMap Sector.vertices ⊆ allVertices)
    (good : ∀ s ∈ rows, s.anchor = none → Fits v s) :
    2009*(count (fun _ => true) rows-4) + 804807*(count mediumOrStrong rows-4) +
      240833*(count strong rows-4) ≤ mass v allVertices := by
  have nodup := anchors_distinct rep rows represented unique
  have sub : rows.filterMap Sector.anchor ⊆ List.finRange 4 := fun i _ => List.mem_finRange i
  have four := nodup.length_le_of_subset sub
  simp only [List.length_finRange] at four
  have x := count_le (fun _ => true) rows
  have y := count_le mediumOrStrong rows
  have z := count_le strong rows
  have a := free_mass v rows good
  have b := mass_subset v unique subset
  omega

end Erdos1052.PrimitiveSectorCount
