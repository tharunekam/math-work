module
prelude
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos41.SchurMarkerCancellation
open scoped BigOperators

/-- A zero-mass integral signed measure of total variation at most two
cannot annihilate an injective scalar coordinate unless it is zero. -/
theorem unit (F : Finset Nat) (h t : Nat → Int)
    (distinct : ∀i∈F,∀j∈F,t i=t j → i=j)
    (mass : (∑i ∈ F,h i)=0) (size : (∑i ∈ F,|h i|)≤2)
    (moment : (∑i ∈ F,h i*t i)=0) : ∀i∈F,h i=0 := by
  classical
  by_contra wrong
  have positive : ∃i∈F,0<h i := by
    by_contra none
    apply wrong
    exact (Finset.sum_eq_zero_iff_of_nonpos
      (fun i hi => le_of_not_gt (fun p => none ⟨i,hi,p⟩))).mp mass
  have negative : ∃j∈F,h j<0 := by
    by_contra none
    apply wrong
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun j hj => le_of_not_gt (fun p => none ⟨j,hj,p⟩))).mp mass
  obtain ⟨i,hi,ip⟩ := positive
  obtain ⟨j,hj,jn⟩ := negative
  have diff : j≠i := by rintro rfl; omega
  let J := F.erase i
  let R := J.erase j
  have inJ : j∈J := Finset.mem_erase.mpr ⟨diff,hj⟩
  have peel (f : Nat → Int) :
      (∑u ∈ R,f u)+f j+f i=∑u ∈ F,f u := by
    change (∑u ∈ J.erase j,f u)+f j+f i=∑u ∈ F,f u
    rw [Finset.sum_erase_add J f inJ,show J=F.erase i from rfl,Finset.sum_erase_add F f hi]
  have norm := peel fun u => |h u|
  rw [abs_of_pos ip,abs_of_neg jn] at norm
  have nn : 0≤∑u ∈ R,|h u| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have a : h i=1 := by omega
  have b : h j= -1 := by omega
  have rz : (∑u ∈ R,|h u|)=0 := by omega
  have rem (u : Nat) (hu : u∈R) : h u=0 := abs_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp rz u hu)
  have z : (∑u ∈ R,h u*t u)=0 := Finset.sum_eq_zero (fun u hu => by rw [rem u hu,zero_mul])
  have weighted := peel fun u => h u*t u
  rw [z,a,b,one_mul,neg_one_mul,zero_add,moment] at weighted
  exact diff (distinct j hj i hi (by omega))

/-- In an equality of ordinary triple sums, suppose each three-site gadget
owns marker vectors (1,0),(0,1),(1,1). Distinct low-coordinate discrepancies
then determine the multiplicity of all three roles in every gadget. -/
theorem triples (F : Finset Nat) (px py pz qx qy qz a b c : Nat → Int)
    (nonneg : ∀i∈F,0≤px i ∧ 0≤py i ∧ 0≤pz i ∧ 0≤qx i ∧ 0≤qy i ∧ 0≤qz i)
    (marks : ∀i∈F,px i+pz i=qx i+qz i ∧ py i+pz i=qy i+qz i)
    (pcount : (∑i ∈ F,px i+py i+pz i)=3)
    (qcount : (∑i ∈ F,qx i+qy i+qz i)=3)
    (moment : (∑i ∈ F,px i*a i+py i*b i+pz i*c i) =
      ∑i ∈ F,qx i*a i+qy i*b i+qz i*c i)
    (separate : ∀i∈F,∀j∈F,a i+b i-c i=a j+b j-c j → i=j) :
    ∀i∈F,px i=qx i ∧ py i=qy i ∧ pz i=qz i := by
  let h (i : Nat) := px i-qx i
  let t (i : Nat) := a i+b i-c i
  have coords (i : Nat) (hi : i∈F) :
      px i=qx i+h i ∧ py i=qy i+h i ∧ pz i=qz i-h i := by
    obtain ⟨m,n⟩ := marks i hi
    dsimp [h]
    omega
  have mass : (∑i ∈ F,h i)=0 := calc
    _ = ∑i ∈ F,((px i+py i+pz i)-(qx i+qy i+qz i)) := Finset.sum_congr rfl (by
      intro i hi
      obtain ⟨x,y,z⟩ := coords i hi
      omega)
    _ = 0 := by rw [Finset.sum_sub_distrib,pcount,qcount,sub_self]
  have bound (i : Nat) (hi : i∈F) :
      3*|h i|≤(px i+py i+pz i)+(qx i+qy i+qz i) := by
    obtain ⟨x,y,z⟩ := coords i hi
    obtain ⟨aa,bb,cc,dd,ee,ff⟩ := nonneg i hi
    by_cases p : 0≤h i
    · rw [abs_of_nonneg p]
      omega
    · rw [abs_of_neg (lt_of_not_ge p)]
      omega
  have norm := Finset.sum_le_sum (s := F) bound
  rw [←Finset.mul_sum,Finset.sum_add_distrib,pcount,qcount] at norm
  have weight : (∑i ∈ F,h i*t i)=0 := calc
    _ = ∑i ∈ F,((px i*a i+py i*b i+pz i*c i)-(qx i*a i+qy i*b i+qz i*c i)) :=
      Finset.sum_congr rfl (by
        intro i hi
        obtain ⟨x,y,z⟩ := coords i hi
        rw [x,y,z]
        dsimp only [t]
        ring)
    _ = 0 := by rw [Finset.sum_sub_distrib,moment,sub_self]
  have zero := unit F h t separate mass (by omega) weight
  intro i hi
  obtain ⟨x,y,z⟩ := coords i hi
  have e := zero i hi
  omega

end Erdos41.SchurMarkerCancellation
#print axioms Erdos41.SchurMarkerCancellation.unit
#print axioms Erdos41.SchurMarkerCancellation.triples
