import PhysicalSixSpokes
import SixPinReadout
import SixPinMeasurements
import SixPinRulePhysical

namespace Erdos132.SixPinMeasurements

open Erdos132.PlanarGram (sqDist)
open Erdos132.SixPinClique (Bank)
open Erdos132.SixPinReadout (edgeList)
open Erdos132.SixPinPairCensus (baseWord superword pairHue)
open Erdos132.ReflectedPattern (digit colour)
open Erdos132.PackedSubword (Realizes)

def oldSite (i : Fin 6) : Fin 11 := ⟨i.val,by omega⟩
def newSite (j : Fin 5) : Fin 11 := ⟨6+j.val,by omega⟩

def place7 (a : Fin 5) (i : Fin 7) : Fin 11 :=
  if i.val<6 then oldSite (Fin.ofNat 6 i.val) else newSite a

def place8 (a b : Fin 5) (i : Fin 8) : Fin 11 :=
  if i.val<6 then oldSite (Fin.ofNat 6 i.val) else newSite (if i.val=6 then a else b)

theorem place7_injective : ∀ a,Function.Injective (place7 a) := by decide
theorem place8_injective : ∀ a b,a≠b → Function.Injective (place8 a b) := by decide

theorem Chart.symmetric {A} (q : Chart A) (i j : Fin 11) : q.label i j=q.label j i := by
  by_cases ne : i=j
  · rw [ne]
  · apply q.value_injective
    rw [←q.measured i j ne,←q.measured j i ne.symm,dist_comm]

noncomputable def Chart.squared {A} (q : Chart A) (c : Fin 5) : ℝ := (q.value c)^2

theorem Chart.squared_injective {A} (q : Chart A) : Function.Injective q.squared := by
  intro c d same
  change (q.value c)^2=(q.value d)^2 at same
  apply q.value_injective
  have factor : (q.value c-q.value d)*(q.value c+q.value d)=0 := by nlinarith only [same]
  exact sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_right (ne_of_gt (add_pos (q.positive c) (q.positive d))))

theorem Chart.squared_nonzero {A} (q : Chart A) (c : Fin 5) : q.squared c≠0 :=
  ne_of_gt (pow_pos (q.positive c) _)

def Chart.pinLabel {A} (q : Chart A) (i j : Nat) : Nat :=
  (q.label (oldSite (Fin.ofNat 6 i)) (oldSite (Fin.ofNat 6 j))).val

def Chart.matches {A} (q : Chart A) (base : Bank) : Prop :=
  base.base=(edgeList (List.range 6)).map (fun e=>q.pinLabel e.1 e.2)

def Chart.starCode {A} (q : Chart A) (a : Fin 5) : Nat :=
  Erdos132.PhysicalSixSpokes.code (fun i=>q.label (oldSite i) (newSite a))

theorem Chart.base_read {A} (q : Chart A) (b : Bank) (fit : q.matches b) {i j : Nat}
    (hi : i<6) (hj : j<6) (lt : i<j) : digit 6 (baseWord b) i j=q.pinLabel i j :=
  Erdos132.SixPinReadout.read_base b q.pinLabel fit
    (fun p _=>(q.label _ _).isLt.trans (by decide)) ⟨i,hi⟩ ⟨j,hj⟩ lt

theorem Chart.star_read {A} (q : Chart A) (a : Fin 5) {i : Nat} (hi : i<6) :
    Erdos132.SixPinRules.spoke (q.starCode a) i=
      (q.label (oldSite (Fin.ofNat 6 i)) (newSite a)).val := by
  have eq : Fin.ofNat 6 i=(⟨i,hi⟩ : Fin 6) := Fin.ext (Nat.mod_eq_of_lt hi)
  rw [eq]
  exact Erdos132.PhysicalSixSpokes.read _ ⟨i,hi⟩

theorem Chart.pair_read {A} (q : Chart A) (base : Bank) (fit : q.matches base)
    (a b : Fin 5) (i j : Fin 8) (lt : i<j) :
    pairHue base (q.starCode a) (q.starCode b) (q.label (newSite a) (newSite b)).val i j=
      (q.label (place8 a b i) (place8 a b j)).val := by
  have less : i.val<j.val := lt
  simp only [pairHue,Nat.min_eq_left less.le,Nat.max_eq_right less.le,place8]
  by_cases hj : j.val<6
  · have hi : i.val<6 := by omega
    simp only [if_pos hi,if_pos hj]
    exact q.base_read base fit hi hj less
  · simp only [if_neg hj]
    by_cases hi : i.val<6
    · simp only [if_pos hi]
      by_cases which : j.val=6
      · simp only [if_pos which]
        exact q.star_read a hi
      · simp only [if_neg which]
        exact q.star_read b hi
    · have first : i.val=6 := by omega
      have last : j.val≠6 := by omega
      simp only [if_neg hi,if_pos first,if_neg last]

theorem Chart.two_site_model {A} (q : Chart A) (base : Bank) (fit : q.matches base)
    (a b : Fin 5) (apart : a≠b) :
    Realizes 8 5 (superword base (q.starCode a) (q.starCode b) (q.label (newSite a) (newSite b)).val) := by
  refine ⟨fun i=>q.site (place8 a b i),q.squared,q.squared_injective,q.squared_nonzero,?_⟩
  intro i j lt
  have code :
      colour (k:=5) (superword base (q.starCode a) (q.starCode b) (q.label (newSite a) (newSite b)).val) i j=
        q.label (place8 a b i) (place8 a b j) := by
    apply Fin.ext
    change digit 8 _ i j%5=_
    rw [Erdos132.SixPinReadout.read_pair _ _ _ _ (q.label _ _).isLt i j lt,
      q.pair_read base fit a b i j lt,Nat.mod_eq_of_lt (q.label _ _).isLt]
  rw [code]
  exact congrArg (fun x : ℝ=>x^2) (q.measured _ _ ((place8_injective a b apart).ne (ne_of_lt lt)))

private theorem chart_hue_symm (base star i j : Nat) :
    Erdos132.SixPinRules.hue base star i j=Erdos132.SixPinRules.hue base star j i := by
  by_cases hi : i=6
  · by_cases hj : j=6 <;> simp [Erdos132.SixPinRules.hue,hi,hj]
  · by_cases hj : j=6
    · simp [Erdos132.SixPinRules.hue,hi,hj]
    · simp only [Erdos132.SixPinRules.hue,if_neg hi,if_neg hj,digit,min_comm i j,max_comm i j]

theorem Chart.single_read {A} (q : Chart A) (base : Bank) (fit : q.matches base)
    (a : Fin 5) (i j : Fin 7) (lt : i<j) :
    Erdos132.SixPinRules.hue (baseWord base) (q.starCode a) i j=
      (q.label (place7 a i) (place7 a j)).val := by
  have less : i.val<j.val := lt
  have hi : i.val<6 := by omega
  have ine : i.val≠6 := by omega
  simp only [Erdos132.SixPinRules.hue,if_neg ine,place7,if_pos hi]
  by_cases hj : j.val<6
  · have jne : j.val≠6 := by omega
    simp only [if_neg jne,if_pos hj]
    exact q.base_read base fit hi hj less
  · have eq : j.val=6 := by omega
    simp only [if_pos eq,if_neg hj]
    exact q.star_read a hi

theorem Chart.one_site_model {A} (q : Chart A) (base : Bank) (fit : q.matches base)
    (a : Fin 5) : Erdos132.SixPinRules.Model (baseWord base) (q.starCode a) := by
  refine ⟨fun i=>q.site (place7 a i),q.squared,q.squared_injective,q.squared_nonzero,?_⟩
  intro i j ne
  have readAll : Erdos132.SixPinRules.hue (baseWord base) (q.starCode a) i j=
      (q.label (place7 a i) (place7 a j)).val := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact q.single_read base fit a i j lt
    · rw [chart_hue_symm,q.single_read base fit a j i gt,q.symmetric (place7 a j) (place7 a i)]
  have eq : Fin.ofNat 5 (Erdos132.SixPinRules.hue (baseWord base) (q.starCode a) i j)=
      q.label (place7 a i) (place7 a j) := by
    apply Fin.ext
    change _%5=_
    rw [readAll,Nat.mod_eq_of_lt (q.label _ _).isLt]
  rw [eq]
  exact congrArg (fun x : ℝ=>x^2) (q.measured _ _ ((place7_injective a).ne ne))

end Erdos132.SixPinMeasurements
#print axioms Erdos132.SixPinMeasurements.place7_injective
#print axioms Erdos132.SixPinMeasurements.place8_injective
#print axioms Erdos132.SixPinMeasurements.Chart.symmetric
#print axioms Erdos132.SixPinMeasurements.Chart.squared_injective
#print axioms Erdos132.SixPinMeasurements.Chart.squared_nonzero
#print axioms Erdos132.SixPinMeasurements.Chart.base_read
#print axioms Erdos132.SixPinMeasurements.Chart.star_read
#print axioms Erdos132.SixPinMeasurements.Chart.pair_read
#print axioms Erdos132.SixPinMeasurements.Chart.two_site_model
#print axioms Erdos132.SixPinMeasurements.Chart.single_read
#print axioms Erdos132.SixPinMeasurements.Chart.one_site_model
