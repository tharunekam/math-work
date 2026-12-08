import CappedStarCharts
import CappedHeptagon5483
import CappedHexNormalization

namespace Erdos132.CappedStar
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.FourCoefficient
open Erdos132.CappedEleven (Context)
open Erdos132.ReflectedPattern (colour)
open Polynomial

theorem irreducible (c : Kind) : Irreducible (modulusPoly (modulus c)) := by
  cases c
  · simpa [modulus,modulusPoly] using (Polynomial.irreducible_X : Irreducible (X : ℚ[X]))
  · have parent := Erdos132.SpectrumFields.Moduli.irr24
    have equal : modulusPoly (modulus .hept)=
        Erdos132.SpectrumFields.Moduli.p24.map (Int.castRingHom ℚ) := by
      simp [modulus,modulusPoly,Erdos132.SpectrumFields.Moduli.p24]
      ring
    rw [equal]
    exact parent

def reorder (c : Kind) (i : Fin 7) : Fin 7 :=
  ⟨permute c i.val,by cases c <;> fin_cases i <;> decide⟩

theorem reorder_twice (c : Kind) (i : Fin 7) : reorder c (reorder c i)=i := by
  cases c <;> fin_cases i <;> rfl

private theorem lookup (c : Kind) (i j : Fin 7) (lt : reorder c i<reorder c j) :
    (colour (k:=4) (model c) (reorder c i) (reorder c j)).val<3 ∧ base c i.val j.val=
    old c (colour (k:=4) (model c) (reorder c i) (reorder c j)).val := by
  cases c <;> revert i j <;> decide +kernel

def rootParameter (c : Kind) (R : Nat→ℝ) : ℝ :=
  match c with | .hex=>0 | .hept=>(R 1)^2/(R 0)^2

theorem old_scale (c : Kind) {A : Finset Plane} {x : Nat→Plane} {R : Nat→ℝ}
    (ctx : Context A 7 x R) (table : ∀ i j : Fin 7,i<j →
      sqDist (x i.val) (x j.val)=(R (colour (k:=4) (model c) i j).val)^2) :
    equation (modulus c) (rootParameter c R)=0 ∧
      ∀i : Fin 3,ev (rootParameter c R) (old c i.val)=(R i.val)^2/(R 0)^2 := by
  have pos := ctx.square_positive 0
  cases c with
  | hex =>
    obtain ⟨one,two⟩ := Erdos132.CappedHexNormalization.normalized ctx table
    refine ⟨by simp [equation,modulus,rootParameter],?_⟩
    intro i
    fin_cases i <;> simp [old,rootParameter,one,two,pos.ne'] <;> field_simp [pos.ne'] <;> ring
  | hept =>
    obtain ⟨poly,sq⟩ := Erdos132.CappedEleven.normalized_heptagon ctx table
    refine ⟨?_,?_⟩
    · simp [modulus,equation,rootParameter] at *
      linarith only [poly]
    · intro i
      fin_cases i
      · simp [old,pos.ne']
      · simp [old,parameter,ev,eval,rootParameter]
      · change 1+(-2:ℝ)*((R 1)^2/(R 0)^2)+1*((R 1)^2/(R 0)^2)^2+0*((R 1)^2/(R 0)^2)^3=
          (R 2)^2/(R 0)^2
        rw [sq]
        field_simp [pos.ne']
        ring

theorem old_pairs (c : Kind) {A : Finset Plane} {x : Nat→Plane} {R : Nat→ℝ}
    (ctx : Context A 7 x R) (table : ∀ i j : Fin 7,i<j →
      sqDist (x i.val) (x j.val)=(R (colour (k:=4) (model c) i j).val)^2) (i j : Fin 7) :
    ev (rootParameter c R) (base c i.val j.val)=
      sqDist (x (reorder c i).val) (x (reorder c j).val)/(R 0)^2 := by
  have oldVal := (old_scale c ctx table).2
  have ordered (i j : Fin 7) (lt : reorder c i<reorder c j) :
      ev (rootParameter c R) (base c i.val j.val)=
      sqDist (x (reorder c i).val) (x (reorder c j).val)/(R 0)^2 := by
    obtain ⟨small,same⟩ := lookup c i j lt
    rw [same,table _ _ lt]
    exact oldVal ⟨_,small⟩
  rcases lt_trichotomy (reorder c i) (reorder c j) with lt|eq|gt
  · exact ordered i j lt
  · have same := congrArg (reorder c) eq
    simp only [reorder_twice] at same
    subst j
    simp [base,sqDist]
  · have swap : base c i.val j.val=base c j.val i.val := by simp only [base,min_comm,max_comm]
    rw [swap]
    simpa only [sqDist,dist_comm (x (reorder c i).val) (x (reorder c j).val)] using ordered j i gt

def encode (c : Kind) (h : Fin 7→Nat) : Nat :=
  let b:=radix c
  let d:=fun i=>h i-offset c
  d 0+b*(d 1+b*(d 2+b*(d 3+b*(d 4+b*(d 5+b*d 6)))))

theorem encode_bounds (c : Kind) (h : Fin 7→Nat) (range : ∀i,offset c≤h i ∧ h i<radix c+offset c) :
    encode c h<radix c^7 ∧ ∀ i : Fin 7,digit c (encode c h) i.val=h i := by
  have h0:=range 0
  have h1:=range 1
  have h2:=range 2
  have h3:=range 3
  have h4:=range 4
  have h5:=range 5
  have h6:=range 6
  cases c <;> constructor
  all_goals first | (intro i; fin_cases i) | skip
  all_goals norm_num [encode,radix,offset,digit] at *
  all_goals omega

theorem hues_of_code (c : Kind) (w : Nat) (h : Fin 7→Nat)
    (digits : ∀i : Fin 7,digit c w i.val=h i) : hues c w=Finset.univ.image h := by
  ext k
  change k∈((List.range 7).map (digit c w)).toFinset ↔ _
  simp only [List.mem_toFinset,List.mem_map,List.mem_range,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,small,atI⟩
    exact ⟨⟨i,small⟩,(digits ⟨i,small⟩).symm.trans atI⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i.val,i.isLt,digits i⟩

end Erdos132.CappedStar
#print axioms Erdos132.CappedStar.old_pairs
#print axioms Erdos132.CappedStar.encode_bounds
#print axioms Erdos132.CappedStar.hues_of_code
