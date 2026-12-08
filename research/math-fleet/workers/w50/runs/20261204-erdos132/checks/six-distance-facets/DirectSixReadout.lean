import DirectSixNormalization
import SixPinReadout
import Init.Data.List.FinRange

namespace Erdos132.DirectSixNormalization

open Erdos132.SixPinReadout (edgeList position read_edge)
open Erdos132.ReflectedPattern (digit)

def radix4 : List Nat → Nat
  | [] => 0
  | a::tail => a+4*radix4 tail

theorem radix4_small {ls : List Nat} (bounded : ∀c∈ls,c<4) : radix4 ls<4^ls.length := by
  induction ls with
  | nil => decide
  | cons a tail ih =>
    have first := bounded a (by simp)
    have rest := ih (fun u hu=>bounded u (List.mem_cons_of_mem _ hu))
    change a+4*radix4 tail<4^(tail.length+1)
    rw [Nat.pow_succ']
    omega

theorem radix4_read {ls : List Nat} (small : ∀v∈ls,v<4) {i c : Nat}
    (atSlot : ls[i]?=some c) : (radix4 ls/4^i)%4=c := by
  induction ls generalizing i with
  | nil => simp at atSlot
  | cons a tail ih =>
    have ha:=small a (by simp)
    have rest : ∀v∈tail,v<4 := fun v hv=>small v (List.mem_cons_of_mem _ hv)
    cases i with
    | zero =>
      have eq : a=c := by simpa using atSlot
      subst c
      change ((a+4*radix4 tail)/4^0)%4=a
      simp only [Nat.pow_zero,Nat.div_one]
      omega
    | succ i =>
      have remove : (a+4*radix4 tail)/4=radix4 tail := by omega
      change ((a+4*radix4 tail)/4^(i+1))%4=c
      rw [Nat.pow_succ',←Nat.div_div_eq_div_mul,remove]
      exact ih rest (by simpa using atSlot)

theorem all_decoded {ls : List Nat} (small : ∀v∈ls,v<4) :
    (List.range ls.length).map (fun i=>radix4 ls/4^i%4)=ls := by
  apply List.ext_getElem (by simp)
  intro i _ hi
  simp only [List.getElem_map,List.getElem_range]
  exact radix4_read small (getElem?_eq_getElem hi)

def star {n : Nat} (f : Fin n → Fin 4) :=
  radix4 ((List.finRange n).map (fun i=>(f i).val))

theorem star_small {n} (f : Fin n → Fin 4) : star f<4^n := by
  have h : ∀x∈(List.finRange n).map (fun i=>(f i).val),x<4 := by
    intro x hx
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp hx
    exact (f j).isLt
  simpa only [star,List.length_map,List.length_finRange] using radix4_small h

theorem star_at {n} (f : Fin n → Fin 4) (i : Fin n) : star f/4^i.val%4=(f i).val := by
  let vals:=(List.finRange n).map (fun j=>(f j).val)
  have small : ∀x∈vals,x<4 := by
    intro x hx
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp hx
    exact (f j).isLt
  have present : (List.finRange n)[i.val]?=some i := by
    rw [getElem?_eq_getElem (by simpa only [List.length_finRange] using i.isLt)]
    exact congrArg some (Fin.ext (by simp only [List.getElem_finRange,Fin.val_cast]))
  apply radix4_read small
  simp only [vals,List.getElem?_map,present,Option.map_some]

theorem four_slots : ∀i j : Fin 4,i<j →
    (edgeList (List.range 4))[position 4 i j]?=some (i.val,j.val) := by decide

theorem five_slots : ∀i j : Fin 5,i<j →
    (edgeList (List.range 5))[position 5 i j]?=some (i.val,j.val) := by decide

def fourLabels (f : Fin 4 → Fin 4 → Fin 4) : List Nat :=
  (edgeList (List.range 4)).map fun p=>(f (Fin.ofNat 4 p.1) (Fin.ofNat 4 p.2)).val

theorem four_length (f : Fin 4→Fin 4→Fin 4) : (fourLabels f).length=6 := by
  rw [fourLabels,List.length_map]
  decide

theorem four_bounds (f : Fin 4→Fin 4→Fin 4) : ∀c∈fourLabels f,c<4 := by
  intro c hc
  obtain ⟨p,_,rfl⟩:=List.mem_map.mp hc
  exact (f _ _).isLt

theorem four_input (f : Fin 4→Fin 4→Fin 4) (i j : Fin 4) (lt : i<j) :
    digit 4 (input 4 0 (radix4 (fourLabels f))) i j=(f i j).val := by
  have dec:=all_decoded (four_bounds f)
  rw [four_length] at dec
  change digit 4 (Erdos132.SixPinReadout.packed ((List.range 6).map _)) i j=_
  rw [dec]
  have h:=read_edge (fun a b=>(f (Fin.ofNat 4 a) (Fin.ofNat 4 b)).val)
    (fun p _=>(f _ _).isLt.trans (by decide)) (four_slots i j lt)
  have a : Fin.ofNat 4 i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have b : Fin.ofNat 4 j.val=j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  simpa only [a,b] using h

theorem extension_input {n : Nat} (stage : n=5 ∨ n=6) (old raw : Nat)
    (i j : Fin n) (lt : i<j) : digit n (input n old raw) i j=
      if j.val+1=n then raw/4^i.val%4 else digit (n-1) old i j := by
  have notFour : n≠4 := by omega
  let f:=fun x y : Nat=>if y+1=n then raw/4^x%4 else digit (n-1) old x y
  have word : input n old raw=Erdos132.SixPinReadout.packed ((edgeList (List.range n)).map (fun p=>f p.1 p.2)) := by
    simp only [input,if_neg notFour,Erdos132.SixPinReadout.packed,edgeList,List.map_flatMap,List.map_map,Function.comp_def,f]
  rw [word]
  apply read_edge f
  · intro p _
    dsimp only [f]
    split
    · exact (Nat.mod_lt _ (by decide : 0<4)).trans (by decide)
    · exact Nat.mod_lt _ (by decide)
  · rcases stage with rfl|rfl
    · exact five_slots i j lt
    · exact Erdos132.SixPinReadout.six_slots i j lt

end Erdos132.DirectSixNormalization
#print axioms Erdos132.DirectSixNormalization.radix4_small
#print axioms Erdos132.DirectSixNormalization.radix4_read
#print axioms Erdos132.DirectSixNormalization.all_decoded
#print axioms Erdos132.DirectSixNormalization.star_small
#print axioms Erdos132.DirectSixNormalization.star_at
#print axioms Erdos132.DirectSixNormalization.four_input
#print axioms Erdos132.DirectSixNormalization.extension_input
