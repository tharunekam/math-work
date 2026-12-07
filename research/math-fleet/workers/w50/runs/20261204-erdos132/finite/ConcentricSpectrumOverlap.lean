import OrderedAnglePacking
import AngularSumsets

namespace Erdos132.ConcentricSpectrumOverlap

open Finset Real
open scoped Classical Pointwise

private theorem cutoff (g M : ℕ) (gpos : 0<g) (small : g≤M) :
    ∃ H : ℕ, 0<H ∧ 4*M≤g*H ∧ H*g≤5*M := by
  let q := 4*M/g
  have mod := Nat.mod_add_div (4*M) g
  have smallMod := Nat.mod_lt (4*M) gpos
  have eg : g*(q+1)=g*q+g := by ring
  refine ⟨q+1,by omega,?_,?_⟩
  · rw [eg]
    change 4*M%g+g*q=4*M at mod
    omega
  · rw [Nat.mul_comm (q+1) g,eg]
    change 4*M%g+g*q=4*M at mod
    omega

/-- Principal-angle pairs on the two cosine curves with any prescribed
positive increments occur at most twice. The endpoint gap π is included. -/
theorem gap_fibers (g : ℕ) (x y : ℕ → ℝ) (a b : ℝ)
    (positive : 0<b) (different : a≠0 ∨ b≠1)
    (xbox : ∀ i, i≤g → x i∈Set.Icc 0 π) (ybox : ∀ i, i≤g → y i∈Set.Icc 0 π)
    (xin : ∀ i, i<g → x i<x (i+1)) (yin : ∀ i, i<g → y i<y (i+1))
    (xinj : Set.InjOn x (range g : Set ℕ)) (yinj : Set.InjOn y (range g : Set ℕ))
    (law : ∀ i, i≤g → cos (y i)=a+b*cos (x i))
    (h k : ℝ) :
    ((range g).filter (fun i => x (i+1)-x i=h ∧ y (i+1)-y i=k)).card≤2 := by
  classical
  let F := (range g).filter (fun i => x (i+1)-x i=h ∧ y (i+1)-y i=k)
  change F.card≤2
  by_contra! large
  obtain ⟨i,j,_,im,jm,_,ine,_,_⟩ := two_lt_card_iff.mp large
  have info (v : ℕ) (hv : v∈F) : v<g ∧ x v+h=x (v+1) ∧ y v+k=y (v+1) := by
    obtain ⟨m,dx,dy⟩ := mem_filter.mp hv
    exact ⟨mem_range.mp m,by linarith only [dx],by linarith only [dy]⟩
  obtain ⟨ib,ix,iy⟩ := info i im
  obtain ⟨jb,jx,jy⟩ := info j jm
  have ixbox := xbox i ib.le
  have jxbox := xbox j jb.le
  have iybox := ybox i ib.le
  have jybox := ybox j jb.le
  have ixstop := (xbox _ (Nat.succ_le_of_lt ib)).2
  have jxstop := (xbox _ (Nat.succ_le_of_lt jb)).2
  have iystop := (ybox _ (Nat.succ_le_of_lt ib)).2
  have jystop := (ybox _ (Nat.succ_le_of_lt jb)).2
  have hp : 0<h := by linarith only [ix,xin i ib]
  have kp : 0<k := by linarith only [iy,yin i ib]
  have hs : h<π := by
    by_contra! long
    exact ine (xinj (mem_range.mpr ib) (mem_range.mpr jb)
      (by linarith only [ixbox.1,jxbox.1,ixstop,jxstop,ix,jx,long]))
  have ks : k<π := by
    by_contra! long
    exact ine (yinj (mem_range.mpr ib) (mem_range.mpr jb)
      (by linarith only [iybox.1,jybox.1,iystop,jystop,iy,jy,long]))
  have size := Erdos132.PrincipalGapMultiplicity.at_most_two F x y h k a b positive different
    hp hs kp ks (fun v hv => law v (info v hv).1.le)
    (fun v hv => by obtain ⟨mb,dx,dy⟩ := info v hv; rw [dx,dy]; exact law _ (Nat.succ_le_of_lt mb))
    (fun v hv => by obtain ⟨mb,dx,_⟩ := info v hv; refine ⟨(xbox _ mb.le).1,?_⟩; rw [dx]; exact (xbox _ (Nat.succ_le_of_lt mb)).2)
    (fun v hv w hw => xinj (mem_filter.mp hv).1 (mem_filter.mp hw).1)
  omega

/-- For g+1 common lengths encoded in two strict sorted principal-angle
lists, g³ N²≤100 M⁴, where N is the number of translations on each
axis and M is the larger cardinality of the resulting two real sumsets. -/
theorem sorted_overlap (X Y V : Finset ℝ) (g M : ℕ) (x y : ℕ → ℝ) (a b : ℝ)
    (positive : 0<b) (different : a≠0 ∨ b≠1)
    (xbox : ∀ i, i≤g → x i∈Set.Icc 0 π) (ybox : ∀ i, i≤g → y i∈Set.Icc 0 π)
    (xin : ∀ i, i<g → x i<x (i+1)) (yin : ∀ i, i<g → y i<y (i+1))
    (xinj : Set.InjOn x (range g : Set ℕ)) (yinj : Set.InjOn y (range g : Set ℕ))
    (law : ∀ i, i≤g → cos (y i)=a+b*cos (x i))
    (xm : X.card≤M) (ym : Y.card≤M) (small : g≤M)
    (Xmem : ∀ v∈V, ∀ i, i≤g → x i+v∈X) (Ymem : ∀ v∈V, ∀ i, i≤g → y i+v∈Y) :
    g^3*V.card^2≤100*M^4 := by
  rcases Nat.eq_zero_or_pos g with rfl|pos
  · simp
  obtain ⟨H,hpos,ceil,floor⟩ := cutoff g M pos small
  exact Erdos132.OrderedAngleRanks.packing X Y V x y g M H xm ym hpos ceil floor Xmem Ymem
    xin yin (gap_fibers g x y a b positive different xbox ybox xin yin xinj yinj law)

end Erdos132.ConcentricSpectrumOverlap
#print axioms Erdos132.ConcentricSpectrumOverlap.gap_fibers
#print axioms Erdos132.ConcentricSpectrumOverlap.sorted_overlap
