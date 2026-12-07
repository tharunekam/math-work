module
prelude
public import UnfoldedMixedShellCharge
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section
namespace Erdos41.SchurCellPacking
open scoped BigOperators

noncomputable def cell (A : Set Nat) (T i : Nat) : Finset Nat := by
  classical
  exact (Finset.Ico (i*T) (i*T+T)).filter (fun x => x∈A)

theorem member {A : Set Nat} {T i x : Nat} :
    x∈cell A T i ↔ x∈A ∧ i*T≤x ∧ x<i*T+T := by
  classical
  simp only [cell,Finset.mem_filter,Finset.mem_Ico]
  exact ⟨fun h => ⟨h.2,h.1⟩,fun h => ⟨h.2,h.1⟩⟩

private theorem label_unique {A : Set Nat} {T i j x : Nat}
    (first : x∈cell A T i) (second : x∈cell A T j) : i=j := by
  obtain ⟨_,lowI,highI⟩ := member.mp first
  obtain ⟨_,lowJ,highJ⟩ := member.mp second
  rcases lt_trichotomy i j with lt|eq|gt
  · have ord := Nat.mul_le_mul_right T (show i+1≤j by omega)
    rw [Nat.add_mul,Nat.one_mul] at ord
    omega
  · exact eq
  · have ord := Nat.mul_le_mul_right T (show j+1≤i by omega)
    rw [Nat.add_mul,Nat.one_mul] at ord
    omega

private theorem bounds {A : Set Nat} {T i j x y z : Nat} (iPos : 0<i) (jPos : 0<j)
    (xmem : x∈cell A T i) (ymem : y∈cell A T j) (zmem : z∈cell A T (i+j)) :
    x<z ∧ y<z ∧ z<x+y+T ∧ x+y+T-z≤3*T-2 := by
  obtain ⟨_,xl,xu⟩ := member.mp xmem
  obtain ⟨_,yl,yu⟩ := member.mp ymem
  obtain ⟨_,zl,zu⟩ := member.mp zmem
  rw [Nat.add_mul] at zl zu
  have it : T≤i*T := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right T iPos
  have jt : T≤j*T := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right T jPos
  omega

/-- Simultaneously count any finite collection of positive Schur cell triples
(i,j,i+j). The signed output loses its cell indices but keeps both actual
upper sites after the comparison bit is recorded. -/
theorem budget (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A)
    (T : Nat) (F : Finset (Nat × Nat))
    (positive : ∀ p∈F,0<p.1 ∧ 0<p.2) :
    (∑ p ∈ F,(cell A T p.1).card*((cell A T p.2).card*(cell A T (p.1+p.2)).card))≤
      2*(3*T-2) := by
  classical
  let R (p : Nat × Nat) := cell A T p.1 ×ˢ (cell A T p.2 ×ˢ cell A T (p.1+p.2))
  let D := F.sigma R
  let tag (r : (p : Nat × Nat) × (Nat × Nat × Nat)) : Bool × Nat :=
    (decide (r.2.1≤r.2.2.1),r.2.1+r.2.2.1+T-r.2.2.2)
  let V := (Finset.univ : Finset Bool) ×ˢ Finset.Icc 1 (3*T-2)
  have read {i j x y z : Nat} (mem : Sigma.mk (i,j) (x,y,z) ∈ D) :
      0<i ∧ 0<j ∧ x∈cell A T i ∧ y∈cell A T j ∧ z∈cell A T (i+j) := by
    obtain ⟨own,tuple⟩ := Finset.mem_sigma.mp mem
    obtain ⟨xm,yz⟩ := Finset.mem_product.mp tuple
    obtain ⟨ym,zm⟩ := Finset.mem_product.mp yz
    exact ⟨(positive (i,j) own).1,(positive (i,j) own).2,xm,ym,zm⟩
  have maps : Set.MapsTo tag (D : Set _) (V : Set _) := by
    rintro ⟨⟨i,j⟩,x,y,z⟩ h
    obtain ⟨ip,jp,xm,ym,zm⟩ := read h
    obtain ⟨_,_,lower,upper⟩ := bounds ip jp xm ym zm
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_Icc.mpr
      ⟨by change 1≤x+y+T-z; omega,upper⟩⟩
  have inj : Set.InjOn tag (D : Set _) := by
    rintro ⟨⟨i,j⟩,x,y,z⟩ h₁ ⟨⟨a,b⟩,u,v,w⟩ h₂ eq
    obtain ⟨ip,jp,xm,ym,zm⟩ := read h₁
    obtain ⟨ap,bp,um,vm,wm⟩ := read h₂
    obtain ⟨xz,yz,lb,_⟩ := bounds ip jp xm ym zm
    obtain ⟨_,_,ub,_⟩ := bounds ap bp um vm wm
    have side := congrArg Prod.fst eq
    change decide (x≤y)=decide (u≤v) at side
    have out := congrArg Prod.snd eq
    change x+y+T-z=u+v+T-w at out
    obtain ⟨xu,yv,zw⟩ := MixedShellCharge.marked (UnfoldedMixedShellCharge.unique A B)
      (member.mp xm).1 (member.mp ym).1 (member.mp um).1 (member.mp vm).1
      (member.mp zm).1 (member.mp wm).1 (by omega) (by omega) (by omega) side
    subst u
    subst v
    subst w
    have ia := label_unique xm um
    have jb := label_unique ym vm
    subst a
    subst b
    rfl
  have cap := Finset.card_le_card_of_injOn tag maps inj
  simpa only [D,R,V,Finset.card_sigma,Finset.card_product,Finset.card_univ,Fintype.card_bool,
    Nat.card_Icc,Nat.add_sub_cancel] using cap

end Erdos41.SchurCellPacking
#print axioms Erdos41.SchurCellPacking.member
#print axioms Erdos41.SchurCellPacking.budget
