module
public import ProjectionPrefix
public import ProjectionRow
public import ProjectionTarget
public section
namespace Erdos132.Coverage.ProjectionCovered
set_option exponentiation.threshold 4096
open Erdos132.Coverage Erdos132.Coverage.ProjectionCell Erdos132.Coverage.ProjectionGroup
open Erdos132.Coverage.ProjectionRegions Erdos132.Coverage.ProjectionPrefix
open Erdos132.Coverage.ProfileMask Erdos132.Coverage.ProfileOrbit
open Erdos132.Coverage.TriangleJoin Erdos132.Coverage.ProjectionRow

/-- A hash-consed mask is applied to a specific six-site root. Each static
site/colour comparison is checked once for all rows that reuse it. -/
structure Slot (pair : Bool) (parent : Nat) where
  group : Group
  layout : Layout group.signature.k
  stage : group.signature.pair=pair
  valid : good group=true
  inherited : Static group.signature layout parent

@[expose] def blocked {pair : Bool} {parent : Nat} (col : Feature → Nat)
    (s : Slot pair parent) : Nat := region s.group s.layout 4096 col

@[expose] def ready {pair : Bool} {parent : Nat} (x : Nat) (c : Fin 4)
    (s : Slot pair parent) : Bool := decide (First s.group.signature s.layout x c)

theorem row_sound {pair : Bool} {parent : Nat} (ss : List (Slot pair parent))
    (x : Nat) (c : Fin 4) (col : Feature → Nat) (colCorrect : col=column id 4096)
    (eligible : ss.all (ready x c)=true) (domain positive : Nat)
    (cover : domain &&& (positive ||| unionMask (blocked col) ss) = domain)
    (y : Profile) (live : domain.testBit y.val=true) :
    positive.testBit y.val=true ∨ Forbidden (graph (extensions pair parent x y.val c)) := by
  rcases covered _ ss domain positive y.val cover live with hp | ⟨s,mem,bit⟩
  · exact Or.inl hp
  · right
    have fst : First s.group.signature s.layout x c :=
      of_decide_eq_true (List.all_eq_true.mp eligible s mem)
    have h := forbidden_of_hit s.group s.valid s.layout parent x c y s.inherited fst
      (by subst col; exact bit)
    have eq : ambient s.group.signature parent x y.val c=extensions pair parent x y.val c := by
      simp only [ambient,extensions,s.stage]
    rw [eq] at h
    exact h

theorem single {parent : Nat} (ss : List (Slot false parent)) (col : Feature → Nat)
    (colCorrect : col=column id 4096) (elig : ss.all (ready 0 0)=true)
    (profiles : List Profile)
    (cover : (2^4096-1) &&& (profileMask profiles ||| unionMask (blocked col) ss)=2^4096-1)
    (y : Profile) :
    y∈profiles ∨ Forbidden (graph (extensions false parent 0 y.val 0)) := by
  have live : (2^4096-1).testBit y.val=true := by
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true y.isLt
  exact (row_sound ss 0 0 col colCorrect elig _ _ cover y live).imp (mem_of_profile profiles y) id

theorem pairRow {parent : Nat} (ss : List (Slot true parent)) (col : Feature → Nat)
    (colCorrect : col=column id 4096) (x : Profile) (c : Fin 4)
    (elig : ss.all (ready x.val c)=true) (profiles : List Profile) (edges : List Edge)
    (cover : profileMask profiles &&& (adjacencyMask edges c ||| unionMask (blocked col) ss)=
      profileMask profiles) (y : Profile) (live : y∈profiles) :
    ⟨y,c⟩∈edges ∨ Forbidden (graph (extensions true parent x.val y.val c)) :=
  (row_sound ss x.val c col colCorrect elig _ _ cover y (hit_of_mem profiles y live)).imp
    (mem_of_adjacent edges y c) id

end Erdos132.Coverage.ProjectionCovered
#print axioms Erdos132.Coverage.ProjectionCovered.single
#print axioms Erdos132.Coverage.ProjectionCovered.pairRow
