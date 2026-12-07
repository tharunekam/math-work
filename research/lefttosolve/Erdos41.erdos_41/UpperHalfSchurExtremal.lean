module
prelude
public import UpperHalfSchur

@[expose] public section
namespace Erdos41.UpperHalfSchurExtremal
open scoped BigOperators
open UpperHalfSchur

def high (r e : Nat) : Finset Nat := Finset.Ioc (2*r-e) (2*r)
def row (r e : Nat) : Finset Nat := Finset.Icc 1 r ∪ high r e

theorem size (r e : Nat) (hr : e≤r) : (row r e).card=r+e := by
  have split : Disjoint (Finset.Icc 1 r) (high r e) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have a := (Finset.mem_Icc.mp hx).2
    have b := (Finset.mem_Ioc.mp hy).1
    omega
  rw [row,Finset.card_union_of_disjoint split,Nat.card_Icc,high,Nat.card_Ioc]
  omega

theorem target (r e j : Nat) (hr : e≤r) (hj : j<e) :
    (fiber (row r e) (2*r-j)).card=2*e-j-1 := by
  let L := Finset.Icc 1 (e-j-1)
  let M := Finset.Icc (r-j) r
  let H := Finset.Icc (2*r-e+1) (2*r-j-1)
  have eq : fiber (row r e) (2*r-j)=(L∪M)∪H := by
    ext x
    simp only [fiber,row,high,L,M,H,Finset.mem_filter,Finset.mem_union,Finset.mem_Icc,Finset.mem_Ioc]
    omega
  have lm : Disjoint L M := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have low := (Finset.mem_Icc.mp hx).2
    have middle := (Finset.mem_Icc.mp hy).1
    omega
  have sh : Disjoint (L∪M) H := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have upper := (Finset.mem_Icc.mp hy).1
    rcases Finset.mem_union.mp hx with a|a
    · have v := (Finset.mem_Icc.mp a).2
      omega
    · have v := (Finset.mem_Icc.mp a).2
      omega
  rw [eq,Finset.card_union_of_disjoint sh,Finset.card_union_of_disjoint lm]
  simp only [L,M,H,Nat.card_Icc]
  omega

private theorem diagonal (e : Nat) :
    2*(∑ j ∈ Finset.range e,2*e-j-1)+e=3*e^2 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ]
    have rec : (∑ j ∈ Finset.range e,2*(e+1)-j-1) =
      (∑ j ∈ Finset.range e,2*e-j-1)+2*e := by
      calc
        _ = ∑ j ∈ Finset.range e,((2*e-j-1)+2) := by
          apply Finset.sum_congr rfl
          intro j hj
          have inRange := Finset.mem_range.mp hj
          omega
        _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,Nat.nsmul_eq_mul,Nat.mul_comm e 2]
    have square : 3*(e+1)^2 = 3*e^2+6*e+3 := by ring
    change 2*((∑ j ∈ Finset.range e,2*(e+1)-j-1)+(2*(e+1)-e-1))+(e+1)=3*(e+1)^2
    rw [rec,square]
    omega

/-- The sharp lower bound is simultaneously attained for all feasible r,e. -/
theorem attains (r e : Nat) (hr : e≤r) : 2*count r (row r e)+e=3*e^2 := by
  let f (c : Nat) := if r<c then (fiber (row r e) c).card else 0
  have keep : (∑ c ∈ high r e,f c)=count r (row r e) := by
    apply Finset.sum_subset (show high r e⊆row r e from Finset.subset_union_right)
    intro c hc absent
    obtain low | highmem := Finset.mem_union.mp hc
    · exact if_neg (not_lt_of_ge (Finset.mem_Icc.mp low).2)
    · exact False.elim (absent highmem)
  let site (j : Nat) := 2*r-j
  have image : (Finset.range e).image site=high r e := by
    ext c
    constructor
    · intro hc
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hc
      have inRange := Finset.mem_range.mp hj
      change 2*r-j∈Finset.Ioc (2*r-e) (2*r)
      exact Finset.mem_Ioc.mpr ⟨by omega,by omega⟩
    · intro hc
      obtain ⟨lo,up⟩ := Finset.mem_Ioc.mp hc
      exact Finset.mem_image.mpr ⟨2*r-c,Finset.mem_range.mpr (by omega),by dsimp [site]; omega⟩
  have inj : Set.InjOn site (Finset.range e : Finset Nat) := by
    intro x hx y hy eq
    have a := Finset.mem_range.mp hx
    have b := Finset.mem_range.mp hy
    change 2*r-x=2*r-y at eq
    omega
  have tab : count r (row r e)=∑ j ∈ Finset.range e,2*e-j-1 := by
    rw [←keep,←image,Finset.sum_image inj]
    apply Finset.sum_congr rfl
    intro j hj
    have h := Finset.mem_range.mp hj
    have top : r<2*r-j := by omega
    simpa only [f,site,if_pos top] using target r e j hr h
  rw [tab]
  exact diagonal e

end Erdos41.UpperHalfSchurExtremal
#print axioms Erdos41.UpperHalfSchurExtremal.size
#print axioms Erdos41.UpperHalfSchurExtremal.target
#print axioms Erdos41.UpperHalfSchurExtremal.attains
