module
prelude
public import SchurCellPacking
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.Prod

@[expose] public section
namespace Erdos41.FullSchurCellPalette
open SchurCellPacking
open scoped BigOperators

/-- For the cell triple i,j,i+j, record the subtracted site z and the
unordered positive pair, admitting repeated positives. -/
noncomputable def records (A : Set Nat) (T i j : Nat) : Finset ((z : Nat) × (Nat × Nat)) :=
  (cell A T (i+j)).sigma fun _ =>
    (((cell A T i).erase z) ×ˢ ((cell A T j).erase z)).filter (fun p => p.1≤p.2)

noncomputable def occupied (A : Set Nat) (T : Nat) : Finset Nat := by
  classical
  exact (Finset.Icc 0 (2*T-2)).filter (fun x => x∈A)

/-- A single signed label can be charged once across arbitrary nonnegative
cell pairs. A site of the original parent consumes a separate palette place. -/
theorem joint (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A) (T : Nat)
    (width : 0<T) (F : Finset (Nat × Nat)) :
    (∑ p ∈ F,(records A T p.1 p.2).card)+(occupied A T).card≤3*T-2 := by
  classical
  let D := F.sigma (fun p => records A T p.1 p.2)
  let val (d : (p : Nat × Nat) × ((z : Nat) × (Nat × Nat))) : Int :=
    ((d.2.2.1+d.2.2.2 : Nat):Int)-d.2.1
  let V := (Finset.range (3*T-2)).image (fun k : Nat => (k:Int)+1-(T:Int))
  let H := (occupied A T).image (fun x : Nat => (x:Int))
  let Q := D.image val
  have data {i j z x y : Nat} (h : Sigma.mk (i,j) (Sigma.mk z (x,y)) ∈ D) :
      z∈cell A T (i+j) ∧ x∈cell A T i ∧ y∈cell A T j ∧ z≠x ∧ z≠y ∧ x≤y := by
    obtain ⟨_,rec⟩ := Finset.mem_sigma.mp h
    obtain ⟨zc,pr⟩ := Finset.mem_sigma.mp rec
    obtain ⟨pair,le⟩ := Finset.mem_filter.mp pr
    obtain ⟨xe,ye⟩ := Finset.mem_product.mp pair
    obtain ⟨xz,xc⟩ := Finset.mem_erase.mp xe
    obtain ⟨yz,yc⟩ := Finset.mem_erase.mp ye
    exact ⟨zc,xc,yc,xz.symm,yz.symm,le⟩
  have inj : Set.InjOn val (D : Set _) := by
    rintro ⟨⟨i,j⟩,z,x,y⟩ h₁ ⟨⟨a,b⟩,w,u,v⟩ h₂ eq
    obtain ⟨zm,xm,ym,zx,zy,xy⟩ := data h₁
    obtain ⟨wm,um,vm,_,_,uv⟩ := data h₂
    have side : decide (x≤y)=decide (u≤v) := (decide_eq_true xy).trans (decide_eq_true uv).symm
    obtain ⟨xu,yv,zw⟩ := MixedShellCharge.marked (UnfoldedMixedShellCharge.unique A B)
      (member.mp xm).1 (member.mp ym).1 (member.mp um).1 (member.mp vm).1
      (member.mp zm).1 (member.mp wm).1 zx zy eq side
    subst w
    subst u
    subst v
    have ia := label_unique xm um
    have jb := label_unique ym vm
    subst a
    subst b
    rfl
  have off : Disjoint Q H := by
    apply Finset.disjoint_left.mpr
    intro v hv hh
    obtain ⟨⟨⟨i,j⟩,z,x,y⟩,row,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨u,uh,eq⟩ := Finset.mem_image.mp hh
    obtain ⟨zm,xm,ym,zx,zy,_⟩ := data row
    have same : ((x+y : Nat):Int)-z=((u+x : Nat):Int)-x := by
      change (u:Int)=((x+y : Nat):Int)-z at eq
      omega
    have wreck := ProperPairShadow.signed_injective (UnfoldedMixedShellCharge.unique A B)
      (member.mp xm).1 (member.mp ym).1 (Finset.mem_filter.mp uh).2 (member.mp xm).1
      (member.mp zm).1 (member.mp xm).1 zx zy same
    exact zx wreck.1
  have vmem {v : Int} (lo : 1-(T:Int)≤v) (hi : v≤2*(T:Int)-2) : v∈V := by
    let k := (v+(T:Int)-1).toNat
    have hk : (k:Int)=v+(T:Int)-1 := Int.toNat_of_nonneg (by omega)
    refine Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr ?_,?_⟩
    · omega
    · omega
  have included : Q∪H⊆V := by
    intro v hv
    rcases Finset.mem_union.mp hv with rq|rh
    · obtain ⟨⟨⟨i,j⟩,z,x,y⟩,row,rfl⟩ := Finset.mem_image.mp rq
      obtain ⟨zm,xm,ym,_,_,_⟩ := data row
      obtain ⟨_,xl,xu⟩ := member.mp xm
      obtain ⟨_,yl,yu⟩ := member.mp ym
      obtain ⟨_,zl,zu⟩ := member.mp zm
      rw [Nat.add_mul] at zl zu
      change ((x+y : Nat):Int)-z∈V
      exact vmem (by omega) (by omega)
    · obtain ⟨x,xh,rfl⟩ := Finset.mem_image.mp rh
      have hi := (Finset.mem_Icc.mp (Finset.mem_filter.mp xh).1).2
      exact vmem (by omega) (by omega)
  have hsize : H.card=(occupied A T).card := by
    apply Finset.card_image_of_injOn
    intro x _ y _ eq
    exact Int.ofNat_inj.mp eq
  have qsize : Q.card=∑ p ∈ F,(records A T p.1 p.2).card := by
    exact (Finset.card_image_of_injOn inj).trans (Finset.card_sigma _ _)
  have vsize : V.card=3*T-2 := by
    have shiftInj : Set.InjOn (fun k : Nat => (k:Int)+1-(T:Int))
        (Finset.range (3*T-2) : Set Nat) := by
      intro k hk l hl eq
      have hk' : k < 3*T-2 := Finset.mem_range.mp hk
      have hl' : l < 3*T-2 := Finset.mem_range.mp hl
      omega
    exact (Finset.card_image_of_injOn shiftInj).trans (Finset.card_range (3*T-2))
  have total := Finset.card_le_card included
  rwa [Finset.card_union_of_disjoint off,hsize,qsize,vsize] at total

end Erdos41.FullSchurCellPalette
#print axioms Erdos41.FullSchurCellPalette.joint
