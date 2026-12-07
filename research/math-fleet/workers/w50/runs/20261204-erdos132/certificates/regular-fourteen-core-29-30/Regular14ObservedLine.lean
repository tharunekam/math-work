import Regular14LineBudget
import Mathlib.Data.Finset.Sort

namespace Erdos132.RegularFourteenObservedLine

open RegularFourteenOffsets RegularFourteenOffsets.Cubic RegularFourteenCoreCounts RegularFourteenPinSound
open RegularFourteenRows RegularFourteenPhysicalRows OddGridAxis OddGridSpectrum OddOrbitPure PhysicalOddSpokes
open scoped Classical

theorem coordinates (v : Bool) (i : ℕ) (b : ℝ) : direction v i*(b:ℂ)=
    polar b ((((2*i+bit v:ℕ):ℝ)*angle)/2) := by
  have p : direction v i=Complex.exp ((((((2*i+bit v:ℕ):ℝ)*angle)/2:ℝ):ℂ)*Complex.I) := by
    unfold direction omega28
    rw [←Complex.exp_nat_mul]
    congr 1
    unfold angle
    push_cast
    ring
  rw [p]
  apply Complex.ext
  · simp [polar,Complex.mul_re,Complex.exp_ofReal_mul_I_re,mul_comm]
  · simp [polar,Complex.mul_im,Complex.exp_ofReal_mul_I_im,mul_comm]

theorem edge (v : Bool) (b : ℝ) {i j : Fin 14} (ne : i≠j) :
    (dist (direction v i.val*(b:ℂ)) (direction v j.val*(b:ℂ)))^2=
       oldLength (gap i j).val*b^2 := by
  rw [coordinates,coordinates,polar_law]
  have eq := secondary_formula b ne
  unfold secondary at eq
  rw [polar_law] at eq
  have phase : (((2*i.val+bit v:ℕ):ℝ)*angle)/2-(((2*j.val+bit v:ℕ):ℝ)*angle)/2 =
    angle/2+(i.val:ℝ)*angle-(angle/2+(j.val:ℝ)*angle) := by push_cast;ring
  rw [phase]
  exact eq

private theorem checked (i j k l : Fin 14) : quartet i j k l=true := by
  fin_cases i <;> first | exact quartet_0 j k l | exact quartet_1 j k l | exact quartet_2 j k l |
    exact quartet_3 j k l | exact quartet_4 j k l | exact quartet_5 j k l | exact quartet_6 j k l |
    exact quartet_7 j k l | exact quartet_8 j k l | exact quartet_9 j k l | exact quartet_10 j k l |
    exact quartet_11 j k l | exact quartet_12 j k l | exact quartet_13 j k l

private theorem patterns : fano.all (fun L => decide (L.toFinset.card=3) &&
    L.all (fun k => decide (k<7)))=true := by decide +kernel

private theorem apart : ∀i j : Fin 7,i≠j → (sub (old i.val) (old j.val)).norm≠0 := by decide +kernel

theorem record {A : Finset ℂ} (v : Bool) (b : ℝ) (bn : b≠0) (S : Finset (Fin 14))
    (sites : ∀i∈S,direction v i.val*(b:ℂ)∈A) (large : 4≤S.card) :
    ∃L∈fano,∀k∈L,oldLength k*b^2∈(palette A).image Complex.re := by
  classical
  obtain ⟨T,subT,cardT⟩ := Finset.exists_subset_card_eq large
  let f := T.orderEmbOfFin cardT
  have inc (i : Fin 4) : f i∈S := subT (T.orderEmbOfFin_mem cardT i)
  have ord (i j : Fin 4) (ij : i<j) : f i<f j := f.strictMono ij
  have order := And.intro (ord 0 1 (by decide)) (And.intro (ord 1 2 (by decide)) (ord 2 3 (by decide)))
  rcases Bool.or_eq_true_iff.mp (checked (f 0) (f 1) (f 2) (f 3)) with bad|chart
  · exact False.elim ((of_decide_eq_true bad) order)
  obtain ⟨L,hL,good⟩ := List.any_eq_true.mp chart
  have joint (i j : Fin 4) (ij : i≠j) :
      oldLength (gap (f i) (f j)).val*b^2∈(palette A).image Complex.re := by
    have ne : direction v (f i).val*(b:ℂ)≠direction v (f j).val*(b:ℂ) := by
      intro eq
      have e := mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr bn) eq
      have lt1 := (f i).isLt
      have lt2 := (f j).isLt
      have phase : bit v≤1 := by cases v <;> decide
      have ex := prim28.pow_inj (by omega : 2*(f i).val+bit v<28)
        (by omega : 2*(f j).val+bit v<28) e
      exact ij (f.injective (Fin.ext (by omega)))
    have h : sqd (direction v (f i).val*(b:ℂ)) (direction v (f j).val*(b:ℂ))∈palette A :=
      Finset.mem_image.mpr ⟨_,Finset.mem_offDiag.mpr ⟨sites _ (inc i),sites _ (inc j),ne⟩,rfl⟩
    exact Finset.mem_image.mpr ⟨_,h,edge v b (fun eq => ij (f.injective eq))⟩
  refine ⟨L,hL,?_⟩
  intro t ht
  have loc : t∈distances (f 0) (f 1) (f 2) (f 3) := by simpa using List.all_eq_true.mp good t ht
  simp only [distances,List.mem_cons,List.not_mem_nil,or_false] at loc
  rcases loc with rfl|rfl|rfl|rfl|rfl|rfl
  · exact joint 0 1 (by decide)
  · exact joint 0 2 (by decide)
  · exact joint 0 3 (by decide)
  · exact joint 1 2 (by decide)
  · exact joint 1 3 (by decide)
  · exact joint 2 3 (by decide)

theorem few {A : Finset ℂ} (core : grid 14⊆A) (cap : (chords A).card≤14)
    (v : Bool) (b : ℝ) (bn : b≠0) (nu : b^2≠1) (row : P v b⊆(palette A).image Complex.re)
    (S : Finset (Fin 14)) (sites : ∀i∈S,direction v i.val*(b:ℂ)∈A) : S.card≤3 := by
  by_contra! four
  let D := (palette A).image Complex.re
  obtain ⟨L,line,observed⟩ := record v b bn S sites four
  let I := L.toFinset.image oldLength
  obtain ⟨sz,bounds⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp patterns _ line)
  have domain {i : ℕ} (hi : i∈L.toFinset) : i<7 :=
    of_decide_eq_true (List.all_eq_true.mp bounds i (List.mem_toFinset.mp hi))
  have inj : Set.InjOn oldLength (↑L.toFinset : Set ℕ) := by
    intro i hi j hj e
    by_contra ne
    have neq : (⟨i,domain hi⟩:Fin 7)≠⟨j,domain hj⟩ := fun eq => ne (congrArg Fin.val eq)
    exact value_ne_of_norm generator_cubic (apart _ _ neq) (by rw [value_sub];exact sub_eq_zero.mpr e)
  have size : I.card=3 := (Finset.card_image_of_injOn inj).trans (of_decide_eq_true sz)
  have inO : I⊆O := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (⟨k,domain hk⟩:Fin 7))
  have sec : ∀x∈I,x*b^2∈D := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
    exact observed k (List.mem_toFinset.mp hk)
  have budget := (RegularFourteenSingleOrbit.squared_card A).trans cap
  obtain ⟨i,j,ne,rat⟩ := RegularFourteenOffsetForcing.ratio D I v b bn nu budget (old_in core) row inO size.ge sec
  have impossible := RegularFourteenLineBudget.fifteen_of_line D v b bn i j ne rat L line (old_in core) row observed
  omega

#print axioms coordinates
#print axioms edge
#print axioms record
#print axioms few

end Erdos132.RegularFourteenObservedLine
