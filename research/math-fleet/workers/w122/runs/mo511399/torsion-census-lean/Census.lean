import Cutoff
import Chunk00
import Chunk01
import Chunk02
import Chunk03
import Chunk04
import Chunk05
import Chunk06
import Chunk07
import Chunk08
import Chunk09
import Chunk10
import Chunk11
import Chunk12
import Chunk13
import Chunk14
import Chunk15

namespace MO511399.Census
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def allRows := chunk00 ++ chunk01 ++ chunk02 ++ chunk03 ++ chunk04 ++ chunk05 ++ chunk06 ++ chunk07 ++ chunk08 ++ chunk09 ++ chunk10 ++ chunk11 ++ chunk12 ++ chunk13 ++ chunk14 ++ chunk15

def coord (s : Row) : Nat × Nat × Nat × Nat := (s.a,s.b,s.x,s.o)
def admissible (a b x : Nat) : Bool :=
  let h : Int := (a:Int)*b*x-b-2*a
  0<a && a<b && 0<x && (h≤0 || h*h<16*(a:Int)*b)
def triples : List (Nat × Nat × Nat) := (List.range 7).flatMap fun a =>
  (List.range 100).flatMap fun b =>
    ((List.range 5).filter fun x => admissible a b x).map fun x => (a,b,x)
def keys : List (Nat × Nat × Nat × Nat) := triples.flatMap fun (a,b,x) =>
  (List.range 4).map fun o => (a,b,x,o)

theorem count_triples : triples.length=187 := by decide
theorem cover : allRows.map coord=keys := by decide
theorem checked : allRows.all checkRow=true := by
  simp only [allRows,List.all_append,chunk00_checked,chunk01_checked,chunk02_checked,chunk03_checked,chunk04_checked,chunk05_checked,chunk06_checked,chunk07_checked,chunk08_checked,chunk09_checked,chunk10_checked,chunk11_checked,chunk12_checked,chunk13_checked,chunk14_checked,chunk15_checked] <;> rfl

theorem exhaustive (a b x o c : Nat) (ha : a<7) (hb : b<100) (hx : x<5)
    (ho : o<4) (ht : admissible a b x=true) (hc : b<c)
    (h : evalE (c:Int) (expr a b x o)=0) : exception a b x o c := by
  have hm : (a,b,x) ∈ triples := by
    apply List.mem_flatMap.mpr
    refine ⟨a,List.mem_range.mpr ha,List.mem_flatMap.mpr ?_⟩
    refine ⟨b,List.mem_range.mpr hb,List.mem_map.mpr ?_⟩
    exact ⟨x,List.mem_filter.mpr ⟨List.mem_range.mpr hx,ht⟩,rfl⟩
  have hk : (a,b,x,o)∈keys :=
    List.mem_flatMap.mpr ⟨(a,b,x),hm,List.mem_map.mpr ⟨o,List.mem_range.mpr ho,rfl⟩⟩
  rw [← cover] at hk
  obtain ⟨s,hmem,heq⟩ := List.mem_map.mp hk
  have hh := List.all_eq_true.mp checked s hmem
  obtain ⟨a',b',x',o',d,fs⟩ := s
  simp [coord] at heq
  rcases heq with ⟨rfl,rfl,rfl,rfl⟩
  exact row_sound _ c hc hh h


theorem exhaustive_under_pruning (a b x o c : Nat) (hb : b<100) (ho : o<4)
    (ht : admissible a b x=true) (hc : b<c)
    (h : evalE (c:Int) (expr a b x o)=0) : exception a b x o c := by
  have h' := ht
  simp only [admissible,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h'
  obtain ⟨⟨⟨ha,hab⟩,hx⟩,hgap⟩ := h'
  have cut := cutoff (a := (a:Int)) (b := (b:Int)) (x := (x:Int))
    (by omega) (by omega) (by omega) (by grind)
  exact exhaustive a b x o c (by omega) hb (by omega) ho ht hc h


theorem positive_controls :
    evalE 9 (expr 1 4 1 0)=0 ∧ evalE 35 (expr 3 8 1 3)=0 ∧
    (1*1+1)*(4*1+1)*(9*1+1)=(10:Nat)^2 ∧
    (3*1+1)*(8*1+1)*(35*1+1)=(36:Nat)^2 := by decide

theorem complete_root_list (a b x o c : Nat) (hb : b<100) (ho : o<4)
    (ht : admissible a b x=true) (hc : b<c) :
    evalE (c:Int) (expr a b x o)=0 ↔ exception a b x o c := by
  constructor
  · exact exhaustive_under_pruning a b x o c hb ho ht hc
  · intro h
    obtain h | h := h
    · rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩
      exact positive_controls.1
    · rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩
      exact positive_controls.2.1

#print axioms complete_root_list
#print axioms positive_controls

#print axioms exhaustive_under_pruning

#print axioms exhaustive
end MO511399.Census
