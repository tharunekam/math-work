import Regular14EqualityGeometry
import Regular14Nineteen

namespace Erdos132.RegularFourteenEqualityPhysical

open RegularFourteenOffsets RegularFourteenOffsets.Cubic RegularFourteenPinSound RegularFourteenRows
open RegularFourteenPhysicalRows RegularFourteenSingleOrbit RegularFourteenObservedLine RegularFourteenNineteen
open RegularFourteenEqualityField RegularFourteenEqualityTable RegularFourteenEqualityOrder
open RegularFourteenEqualityGeometry RegularFourteenEqualityTransfer
open OddGridAxis OddGridSpectrum OddOrbitPure PhysicalOddSpokes
open scoped Classical

private theorem gap_agrees : ∀i j : Fin 14,i<j →
    RegularFourteenEqualityTable.gap i.val j.val=(RegularFourteenCoreCounts.gap i j).val := by decide +kernel

private theorem directions_differ (v : Bool) (b : ℝ) (bn : b≠0) {i j : Fin 14} (ne : i≠j) :
    direction v i.val*(b:ℂ)≠direction v j.val*(b:ℂ) := by
  intro eq
  have same := mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr bn) eq
  have hi := i.isLt
  have hj := j.isLt
  have bv : bit v≤1 := by cases v <;> decide
  have exactPower := prim28.pow_inj (by omega : 2*i.val+bit v<28)
    (by omega : 2*j.val+bit v<28) same
  exact ne (Fin.ext (by omega))

private theorem sq_size (v : Bool) (i : Nat) (b : ℝ) : ‖direction v i*(b:ℂ)‖^2=b^2 := by
  have unit := unit_of_root (by decide : 28≠0) ((mem_grid (by decide : 0<28)).mp (dir_root v i))
  rw [norm_mul,unit,one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs]

private theorem proj {A : Finset ℂ} {x y : ℂ} (hx : x∈A) (hy : y∈A) (ne : x≠y) :
    (dist x y)^2∈(palette A).image Complex.re :=
  Finset.mem_image.mpr ⟨sqd x y,Finset.mem_image.mpr ⟨(x,y),Finset.mem_offDiag.mpr ⟨hx,hy,ne⟩,rfl⟩,rfl⟩

theorem physical_triplet {A : Finset ℂ} (core : grid 14⊆A) (cap : (chords A).card≤14)
    (center : (0:ℂ)∈A) (v : Bool) (b : ℝ) (bn : b≠0) (nu : b^2≠1)
    (i j k : Fin 14) (ij : i<j) (jk : j<k)
    (mi : direction v i.val*(b:ℂ)∈A) (mj : direction v j.val*(b:ℂ)∈A)
    (mk : direction v k.val*(b:ℂ)∈A) :
    Classified generator (H true) b (bit v) (normal (i.val,j.val,k.val)) := by
  let D := (palette A).image Complex.re
  have oneG : (1:ℂ)∈grid 14 := (mem_grid (by decide : 0<14)).mpr (one_pow 14)
  have one : (1:ℝ)∈D := by
    have x := proj center (core oneG) zero_ne_one
    simpa [dist_eq_norm] using x
  let z := direction v i.val*(b:ℂ)
  have zn : z≠0 := by
    have phase := unit_of_root (by decide : 28≠0) ((mem_grid (by decide : 0<28)).mp (dir_root v i.val))
    exact mul_ne_zero (nonzero_of_unit phase) (Complex.ofReal_ne_zero.mpr bn)
  have radius : b^2∈D := by
    have x := proj mi center zn
    rw [dist_zero_right,sq_size] at x
    exact x
  have out : z∉grid 14 := by
    intro hz
    have n := unit_of_root (by decide : 14≠0) ((mem_grid (by decide : 0<14)).mp hz)
    have sq := sq_size v i.val b
    change ‖z‖^2=b^2 at sq
    rw [n,one_pow] at sq
    exact nu sq.symm
  apply classify_triplet D ((squared_card A).trans cap) v b bn i j k ij jk (old_in core)
    one radius (angular_in core v i.val b mi out)
  have meas {u w : Fin 14} (uw : u<w) (hu : direction v u.val*(b:ℂ)∈A)
      (hw : direction v w.val*(b:ℂ)∈A) : oldLength (RegularFourteenEqualityTable.gap u.val w.val)*b^2∈D := by
    have zz := proj hu hw (directions_differ v b bn uw.ne)
    rw [edge v b uw.ne,←gap_agrees u w uw] at zz
    exact zz
  intro n hn
  simp only [offsets,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl
  · exact meas ij mi mj
  · exact meas (ij.trans jk) mi mk
  · exact meas jk mj mk

noncomputable def modelRadii : Fin 3 → ℝ :=
  ![value generator (⟨2,1,-1⟩ : Cubic),value generator (⟨-1,0,1⟩ : Cubic),value generator (⟨-1,1,0⟩ : Cubic)]

def modelKey : Fin 3 → Nat := ![529,7,73]

theorem only_three {b : ℝ} {v : Bool} {key : Nat} (bn : b≠0) (nu : b^2≠1)
    (hyp : Classified generator (H true) b (bit v) key) :
    v=false ∧ ∃g : Fin 3,key=modelKey g ∧ b^2=(modelRadii g)^2 := by
  obtain ⟨n,hn,ok,e⟩ := hyp
  let i : Fin 9 := ⟨n,hn⟩
  change allowed (bit v) key i.val=true at ok
  change b=atValue generator (H true) (solutions[i.val]!) at e
  fin_cases i <;> cases v <;>
    simp [allowed,bit,solutions,atValue,econst,embed,eneg,value_constant,value_neg] at ok e <;>
    first
    | contradiction
    | exact False.elim (nu (by rw [e];norm_num))
    | exact ⟨rfl,0,ok,by rw [e];norm_num [modelRadii]⟩
    | exact ⟨rfl,1,ok,by rw [e];norm_num [modelRadii]⟩
    | exact ⟨rfl,2,ok,by rw [e];norm_num [modelRadii]⟩

#print axioms physical_triplet
#print axioms only_three

end Erdos132.RegularFourteenEqualityPhysical
