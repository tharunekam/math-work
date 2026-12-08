import SevenPinChart
import Init.Data.List.FinRange

namespace Erdos132.SevenPinGeometry

open Erdos132.SixPinRules (spoke pack5)
open Erdos132.SixPinMeasurements (Chart)
open Erdos132.SixPinReadout (edgeList read_edge)
open Erdos132.ReflectedPattern (digit colour)
open Erdos132.PinReducer (edgeHue Model)
open Erdos132.PackedSubword (Realizes)
open Erdos132.SevenAnchorPairs (Bank)
open Erdos132.ShortStarCover (pairWord)
open Erdos132.PlanarGram (sqDist)

theorem pack5_small {ls : List Nat} (bounded : ∀c∈ls,c<5) : pack5 ls<5^ls.length := by
  induction ls with
  | nil => decide
  | cons a tail ih =>
    have first := bounded a (by simp)
    have rest := ih (fun u hu=>bounded u (List.mem_cons_of_mem _ hu))
    change a+5*pack5 tail<5^(tail.length+1)
    rw [Nat.pow_succ']
    omega

theorem pack5_read {ls : List Nat} (small : ∀v∈ls,v<5) {i c : Nat}
    (atSlot : ls[i]?=some c) : (pack5 ls/5^i)%5=c := by
  induction ls generalizing i with
  | nil => simp at atSlot
  | cons a tail ih =>
    have ha:=small a (by simp)
    have rest : ∀v∈tail,v<5 := fun v hv=>small v (List.mem_cons_of_mem _ hv)
    cases i with
    | zero =>
      have eq : a=c := by simpa using atSlot
      subst c
      change ((a+5*pack5 tail)/5^0)%5=a
      simp only [Nat.pow_zero,Nat.div_one]
      omega
    | succ i =>
      have remove : (a+5*pack5 tail)/5=pack5 tail := by omega
      change ((a+5*pack5 tail)/5^(i+1))%5=c
      rw [Nat.pow_succ',←Nat.div_div_eq_div_mul,remove]
      exact ih rest (by simpa using atSlot)

theorem all_decoded {ls : List Nat} (small : ∀v∈ls,v<5) :
    (List.range ls.length).map (fun i=>pack5 ls/5^i%5)=ls := by
  apply List.ext_getElem (by simp)
  intro i _ hi
  simp only [List.getElem_map,List.getElem_range]
  exact pack5_read small (getElem?_eq_getElem hi)

def encode {n : Nat} (f : Fin n → Fin 5) :=
  pack5 ((List.finRange n).map (fun i=>(f i).val))

theorem encoded_small {n} (f : Fin n → Fin 5) : encode f<5^n := by
  have h : ∀x∈(List.finRange n).map (fun i=>(f i).val),x<5 := by
    intro x hx
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp hx
    exact (f j).isLt
  simpa only [encode,List.length_map,List.length_finRange] using pack5_small h

theorem encoded_at {n} (f : Fin n → Fin 5) (i : Fin n) : encode f/5^i.val%5=(f i).val := by
  let vals:=(List.finRange n).map (fun j=>(f j).val)
  have small : ∀x∈vals,x<5 := by
    intro x hx
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp hx
    exact (f j).isLt
  have present : (List.finRange n)[i.val]?=some i := by
    rw [getElem?_eq_getElem (by simpa only [List.length_finRange] using i.isLt)]
    exact congrArg some (Fin.ext (by simp only [List.getElem_finRange,Fin.val_cast]))
  apply pack5_read small
  simp only [vals,List.getElem?_map,present,Option.map_some]

def code {A} (q : Chart A) (a : Fin 4) : Nat := encode (fun i=>q.label (pin i) (outside a))

theorem ray {A} (q : Chart A) (a : Fin 4) {v : Nat} (hv : v<7) :
    spoke (code q a) v=(q.label (pin (Fin.ofNat 7 v)) (outside a)).val := by
  have eq : Fin.ofNat 7 v=(⟨v,hv⟩ : Fin 7) := Fin.ext (Nat.mod_eq_of_lt hv)
  rw [eq]
  exact encoded_at _ ⟨v,hv⟩

theorem fixed_edge {A} (q : Chart A) {word : Nat} (given : Form q word) {i j : Nat}
    (hi : i<7) (hj : j<7) (lt : i<j) :
    digit 7 word i j=(q.label (pin (Fin.ofNat 7 i)) (pin (Fin.ofNat 7 j))).val := by
  have ei : Fin.ofNat 7 i=(⟨i,hi⟩ : Fin 7) := Fin.ext (Nat.mod_eq_of_lt hi)
  have ej : Fin.ofNat 7 j=(⟨j,hj⟩ : Fin 7) := Fin.ext (Nat.mod_eq_of_lt hj)
  rw [ei,ej]
  exact (given _ _ lt).symm

def select8 (a : Fin 4) (i : Fin 8) : Fin 11 :=
  if i.val<7 then pin (Fin.ofNat 7 i.val) else outside a

def select9 (a b : Fin 4) (i : Fin 9) : Fin 11 :=
  if i.val<7 then pin (Fin.ofNat 7 i.val) else outside (if i.val=7 then a else b)

theorem inject8 : ∀a,Function.Injective (select8 a) := by decide
theorem inject9 : ∀a b,a≠b → Function.Injective (select9 a b) := by decide

private theorem edge_symm (base raw i j : Nat) : edgeHue 7 base raw i j=edgeHue 7 base raw j i := by
  by_cases hi : i=7
  · by_cases hj : j=7 <;> simp [edgeHue,hi,hj]
  · by_cases hj : j=7
    · simp [edgeHue,hi,hj]
    · simp only [edgeHue,if_neg hi,if_neg hj,digit,min_comm i j,max_comm i j]

theorem single_edge {A} (q : Chart A) {w : Nat} (given : Form q w) (a : Fin 4) (i j : Fin 8) (lt : i<j) :
    edgeHue 7 w (code q a) i j=(q.label (select8 a i) (select8 a j)).val := by
  have ij : i.val<j.val := lt
  have hi : i.val<7 := by omega
  have ine : i.val≠7 := by omega
  simp only [edgeHue,if_neg ine,select8,if_pos hi]
  by_cases hj : j.val<7
  · have jne : j.val≠7 := by omega
    simp only [if_neg jne,if_pos hj]
    exact fixed_edge q given hi hj ij
  · have eq : j.val=7 := by omega
    simp only [if_pos eq,if_neg hj]
    exact ray q a hi

theorem single_model {A} (q : Chart A) {w : Nat} (given : Form q w) (a : Fin 4) :
    Model 7 w (code q a) := by
  refine ⟨fun i=>q.site (select8 a i),q.squared,q.squared_injective,q.squared_nonzero,?_⟩
  intro i j ne
  have readEq : edgeHue 7 w (code q a) i j=(q.label (select8 a i) (select8 a j)).val := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact single_edge q given a i j lt
    · rw [edge_symm,single_edge q given a j i gt,q.symmetric (select8 a j) (select8 a i)]
  have label : Fin.ofNat 5 (edgeHue 7 w (code q a) i j)=q.label (select8 a i) (select8 a j) := by
    apply Fin.ext
    change _%5=_
    rw [readEq,Nat.mod_eq_of_lt (q.label _ _).isLt]
  rw [label]
  exact congrArg (fun x : ℝ=>x^2) (q.measured _ _ ((inject8 a).ne ne))

def pairTag (w s t h i j : Nat) : Nat :=
  if j<7 then digit 7 w i j else if i<7 then spoke (if j=7 then s else t) i else h

theorem read_pair_word (bank : Bank) {w : Nat} (old : bank.original.foldr (fun c t=>c+8*t) 0=w)
    (s t h : Nat) (bound : h<5) (i j : Fin 9) (lt : i<j) :
    digit 9 (pairWord bank s t h) i j=pairTag w s t h i j := by
  have word : pairWord bank s t h=Erdos132.SixPinReadout.packed
      ((edgeList (List.range 9)).map (fun p=>pairTag w s t h p.1 p.2)) := by
    simp only [pairWord,old,Erdos132.SixPinReadout.packed,edgeList,List.map_flatMap,List.map_map,
      Function.comp_def,pairTag,spoke]
  rw [word]
  apply read_edge _ ?_ (Erdos132.SevenNormalization.nine_slots i j lt)
  intro p _
  unfold pairTag
  split
  · exact Nat.mod_lt _ (by decide)
  · split
    · exact (Nat.mod_lt _ (by decide : 0<5)).trans (by decide)
    · omega

theorem pair_edge {A} (q : Chart A) {w : Nat} (given : Form q w) (a b : Fin 4)
    (i j : Fin 9) (lt : i<j) :
    pairTag w (code q a) (code q b) (q.label (outside a) (outside b)).val i j=
      (q.label (select9 a b i) (select9 a b j)).val := by
  have ij : i.val<j.val := lt
  simp only [pairTag,select9]
  by_cases hj : j.val<7
  · have hi : i.val<7 := by omega
    simp only [if_pos hi,if_pos hj]
    exact fixed_edge q given hi hj ij
  · simp only [if_neg hj]
    by_cases hi : i.val<7
    · simp only [if_pos hi]
      by_cases which : j.val=7
      · simp only [if_pos which]
        exact ray q a hi
      · simp only [if_neg which]
        exact ray q b hi
    · have first : i.val=7 := by omega
      have last : j.val≠7 := by omega
      simp only [if_neg hi,if_pos first,if_neg last]

theorem pair_model {A} (q : Chart A) {w : Nat} (root : Registered w) (given : Form q w)
    (a b : Fin 4) (apart : a≠b) :
    Realizes 9 5 (pairWord root.context.bank (code q a) (code q b) (q.label (outside a) (outside b))) := by
  refine ⟨fun i=>q.site (select9 a b i),q.squared,q.squared_injective,q.squared_nonzero,?_⟩
  intro i j lt
  have lab : colour (k:=5) (pairWord root.context.bank (code q a) (code q b)
      (q.label (outside a) (outside b))) i j=q.label (select9 a b i) (select9 a b j) := by
    apply Fin.ext
    change digit 9 _ i j%5=_
    rw [read_pair_word _ root.original _ _ _ (q.label _ _).isLt i j lt,
      pair_edge q given a b i j lt,Nat.mod_eq_of_lt (q.label _ _).isLt]
  rw [lab]
  exact congrArg (fun x : ℝ=>x^2) (q.measured _ _ ((inject9 a b apart).ne (ne_of_lt lt)))

end Erdos132.SevenPinGeometry
#print axioms Erdos132.SevenPinGeometry.encoded_small
#print axioms Erdos132.SevenPinGeometry.ray
#print axioms Erdos132.SevenPinGeometry.single_model
#print axioms Erdos132.SevenPinGeometry.pair_model
