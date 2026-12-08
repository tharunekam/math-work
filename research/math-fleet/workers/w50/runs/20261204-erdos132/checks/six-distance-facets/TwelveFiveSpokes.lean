import TwelveFiveMeasurement
import TwelveFiveCertificate

namespace Erdos132.TwelveFiveMeasurement
open Erdos132.ReflectedPattern (digit colour)
open Erdos132.SevenPinGeometry (encoded_at)
open Erdos132.SixPinRules (spoke)
open Erdos132.SixPinReadout (read_edge)
open Erdos132.PinReducer (Model edgeHue)
open Erdos132.PackedSubword (Realizes)
open Erdos132.TwelveFiveTables (Bank pairHue pairWord)
noncomputable def Measurement.squared {A} (q : Measurement A) (c : Fin 5) : ℝ := (q.value c)^2

theorem Measurement.squared_injective {A} (q : Measurement A) : Function.Injective q.squared := by
  intro c d same
  change (q.value c)^2=(q.value d)^2 at same
  apply q.value_injective
  have factor : (q.value c-q.value d)*(q.value c+q.value d)=0 := by nlinarith only [same]
  exact sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_right (ne_of_gt (add_pos (q.positive c) (q.positive d))))

theorem Measurement.squared_nonzero {A} (q : Measurement A) (c : Fin 5) : q.squared c≠0 :=
  ne_of_gt (pow_pos (q.positive c) _)

theorem ray {A} (q : Measurement A) (a : Fin 5) {v : Nat} (hv : v<7) :
    spoke (code q a) v=(q.label (pin (Fin.ofNat 7 v)) (outside a)).val := by
  have eq : Fin.ofNat 7 v=(⟨v,hv⟩ : Fin 7) := Fin.ext (Nat.mod_eq_of_lt hv)
  rw [eq]
  exact encoded_at _ ⟨v,hv⟩

theorem fixed_edge {A} (q : Measurement A) {word : Nat} (given : Form q word) {i j : Nat}
    (hi : i<7) (hj : j<7) (lt : i<j) :
    digit 7 word i j=(q.label (pin (Fin.ofNat 7 i)) (pin (Fin.ofNat 7 j))).val := by
  have ei : Fin.ofNat 7 i=(⟨i,hi⟩ : Fin 7) := Fin.ext (Nat.mod_eq_of_lt hi)
  have ej : Fin.ofNat 7 j=(⟨j,hj⟩ : Fin 7) := Fin.ext (Nat.mod_eq_of_lt hj)
  rw [ei,ej]
  exact (given _ _ lt).symm

def select8 (a : Fin 5) (i : Fin 8) : Fin 12 :=
  if i.val<7 then pin (Fin.ofNat 7 i.val) else outside a

def select9 (a b : Fin 5) (i : Fin 9) : Fin 12 :=
  if i.val<7 then pin (Fin.ofNat 7 i.val) else outside (if i.val=7 then a else b)

theorem inject8 : ∀a,Function.Injective (select8 a) := by decide
theorem inject9 : ∀a b,a≠b → Function.Injective (select9 a b) := by decide

private theorem edge_symm (base raw i j : Nat) : edgeHue 7 base raw i j=edgeHue 7 base raw j i := by
  by_cases hi : i=7
  · by_cases hj : j=7 <;> simp [edgeHue,hi,hj]
  · by_cases hj : j=7
    · simp [edgeHue,hi,hj]
    · simp only [edgeHue,if_neg hi,if_neg hj,digit,min_comm i j,max_comm i j]

theorem single_edge {A} (q : Measurement A) {w : Nat} (given : Form q w) (a : Fin 5) (i j : Fin 8) (lt : i<j) :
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

theorem single_model {A} (q : Measurement A) {w : Nat} (given : Form q w) (a : Fin 5) :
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

theorem pair_edge {A} (q : Measurement A) {w : Nat} (given : Form q w) (a b : Fin 5)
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


theorem pair_model {A} (q : Measurement A) (bank : Bank) (given : Form q bank.base)
    (a b : Fin 5) (apart : a≠b) (u v : Nat) (first : (bank.stars[u]?).getD 0=code q a)
    (last : (bank.stars[v]?).getD 0=code q b) :
    Realizes 9 5 (pairWord bank u v (q.label (outside a) (outside b))) := by
  let h:=(q.label (outside a) (outside b)).val
  have read (i j : Fin 9) (lt : i<j) :
      digit 9 (pairWord bank u v h) i j=pairHue bank u v h i j := by
    apply read_edge _ ?_ (Erdos132.SevenNormalization.nine_slots i j lt)
    intro p _
    unfold pairHue
    split
    · exact Nat.mod_lt _ (by decide)
    · split
      · exact (Nat.mod_lt _ (by decide : 0<5)).trans (by decide)
      · have small:= (q.label (outside a) (outside b)).isLt
        exact small.trans (by decide)
  have equal (i j : Nat) : pairHue bank u v h i j = pairTag bank.base (code q a) (code q b) h i j := by
    simp only [pairHue,pairTag]
    split
    · rfl
    · split
      · by_cases slot : j=7 <;> simp [slot,first,last]
      · rfl
  refine ⟨fun i=>q.site (select9 a b i),q.squared,q.squared_injective,q.squared_nonzero,?_⟩
  intro i j lt
  have tag : colour (k:=5) (pairWord bank u v h) i j=q.label (select9 a b i) (select9 a b j) := by
    apply Fin.ext
    change digit 9 _ i j%5=_
    rw [read i j lt,equal,pair_edge q given a b i j lt,Nat.mod_eq_of_lt (q.label _ _).isLt]
  rw [tag]
  exact congrArg (fun x : ℝ=>x^2) (q.measured _ _ ((inject9 a b apart).ne (ne_of_lt lt)))

end Erdos132.TwelveFiveMeasurement
#print axioms Erdos132.TwelveFiveMeasurement.single_model
#print axioms Erdos132.TwelveFiveMeasurement.pair_model
