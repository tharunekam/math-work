import SixPinPairCensus
import Init.Data.Nat.Bitwise.Lemmas

namespace Erdos132.SixPinReadout

open Erdos132.ReflectedPattern (digit)
open Erdos132.SixPinPairCensus (superword observed pairHue)
open Erdos132.SixPinClique (Bank)

def packed (xs : List Nat) : Nat := xs.foldr (fun a t=>a+8*t) 0

theorem get_digit {xs : List Nat} (small : ∀v∈xs,v<8) {i c : Nat}
    (atSlot : xs[i]?=some c) : (packed xs/8^i)%8=c := by
  induction xs generalizing i with
  | nil => simp at atSlot
  | cons a tail ih =>
    have ha:=small a (by simp)
    have rest : ∀v∈tail,v<8 := fun v hv=>small v (List.mem_cons_of_mem _ hv)
    cases i with
    | zero =>
      have eq : a=c := by simpa using atSlot
      subst c
      change ((a+8*packed tail)/8^0)%8=a
      simp only [Nat.pow_zero,Nat.div_one]
      omega
    | succ i =>
      have remove : (a+8*packed tail)/8=packed tail := by omega
      change ((a+8*packed tail)/8^(i+1))%8=c
      rw [Nat.pow_succ',←Nat.div_div_eq_div_mul,remove]
      exact ih rest (by simpa using atSlot)

def edgeList (vertices : List Nat) : List (Nat × Nat) :=
  vertices.flatMap fun i=>(vertices.filter (fun j=>decide (i<j))).map (i,·)

def position (n i j : Nat) : Nat :=
  let a:=min i j
  let b:=max i j
  a*(2*n-a-1)/2+(b-a-1)

theorem six_slots : ∀i j : Fin 6,i<j →
    (edgeList (List.range 6))[position 6 i j]?=some (i.val,j.val) := by decide

theorem eight_slots : ∀i j : Fin 8,i<j →
    (edgeList (List.range 8))[position 8 i j]?=some (i.val,j.val) := by decide

theorem read_edge {n i j : Nat} {ls : List (Nat × Nat)} (f : Nat→Nat→Nat)
    (bounded : ∀p∈ls,f p.1 p.2<8) (atSlot : ls[position n i j]?=some (i,j)) :
    digit n (packed (ls.map fun p=>f p.1 p.2)) i j=f i j := by
  let labels := ls.map fun p=>f p.1 p.2
  have atLabel : labels[position n i j]?=some (f i j) := by
    simp only [labels,List.getElem?_map,atSlot,Option.map_some]
  have small : ∀c∈labels,c<8 := by
    intro c hc
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hc
    exact bounded p hp
  change ((packed labels >>> (3*position n i j))%8)=f i j
  rw [Nat.shiftRight_eq_div_pow,Nat.pow_mul]
  exact get_digit small atLabel

theorem observed_map (b : Bank) (s t h : Nat) (vs : List Nat) :
    observed b s t h vs=(edgeList vs).map (fun p=>pairHue b s t h p.1 p.2) := by
  simp only [observed,edgeList,List.map_flatMap,List.map_map,Function.comp_def]

theorem read_pair (b : Bank) (s t h : Nat) (width : h<5) (i j : Fin 8) (lt : i<j) :
    digit 8 (superword b s t h) i j=pairHue b s t h i j := by
  unfold superword
  rw [observed_map]
  apply read_edge _ ?_ (eight_slots i j lt)
  intro e _
  dsimp only [pairHue]
  split
  · exact Nat.mod_lt _ (by decide)
  · split
    · exact Nat.lt_trans (Nat.mod_lt _ (by decide : 0<5)) (by decide : 5<8)
    · omega

theorem read_base (b : Bank) (f : Nat→Nat→Nat)
    (measured : b.base=(edgeList (List.range 6)).map (fun p=>f p.1 p.2))
    (bounded : ∀p∈edgeList (List.range 6),f p.1 p.2<8) (i j : Fin 6) (lt : i<j) :
    digit 6 (Erdos132.SixPinPairCensus.baseWord b) i j=f i j := by
  unfold Erdos132.SixPinPairCensus.baseWord
  rw [measured]
  exact read_edge f bounded (six_slots i j lt)

end Erdos132.SixPinReadout
#print axioms Erdos132.SixPinReadout.get_digit
#print axioms Erdos132.SixPinReadout.six_slots
#print axioms Erdos132.SixPinReadout.eight_slots
#print axioms Erdos132.SixPinReadout.read_edge
#print axioms Erdos132.SixPinReadout.observed_map
#print axioms Erdos132.SixPinReadout.read_pair
#print axioms Erdos132.SixPinReadout.read_base
