import TightCircleSides

namespace Erdos132.SweepNormal
open Finset
open scoped Classical
open Erdos132.DiskBoundaryOrder (Vec dot sq)
open Erdos132.TightCircleSides (cross)

def turn (q : Vec) : Vec := (-q.2,q.1)

theorem energy (q x : Vec) : sq q*sq x=(dot q x)^2+(dot (turn q) x)^2 := by
  dsimp [sq,dot,turn]
  ring

theorem normal (X : Finset Vec) (q : Vec) (qp : 0<sq q)
    (xp : ∀x∈X,0<sq x) :
    ∃g : Vec,(∀x∈X,dot g x≠0) ∧ ∀x∈X,0<dot q x→0<dot g x := by
  classical
  let h := turn q
  let root (x : Vec) := -(dot q x)/dot h x
  let R := (X.image root).filter (0<·)
  let S := insert (1:ℝ) R
  have nonempty : S.Nonempty := ⟨1,mem_insert_self _ _⟩
  let c := S.min' nonempty
  have cp : 0<c := by
    have inside : c∈S := min'_mem _ _
    rcases mem_insert.mp inside with e|r
    · rw [e]; norm_num
    · exact (mem_filter.mp r).2
  let α := c/2
  have ap : 0<α := by dsimp [α]; linarith
  have avoid (x : Vec) (hx : x∈X) (rpos : 0<root x) : α<root x := by
    have mem : root x∈S := mem_insert_of_mem (mem_filter.mpr
      ⟨mem_image.mpr ⟨x,hx,rfl⟩,rpos⟩)
    have cap : c≤root x := min'_le _ _ mem
    dsimp [α]; linarith
  let g : Vec := (q.1+α*h.1,q.2+α*h.2)
  have formula (x : Vec) : dot g x=dot q x+α*dot h x := by dsimp [dot,g]; ring
  have zero (x : Vec) (nx : dot h x≠0) : root x*dot h x= -dot q x :=
    div_mul_cancel₀ _ nx
  refine ⟨g,?_,?_⟩
  · intro x hx eq
    rw [formula] at eq
    by_cases zn : dot h x=0
    · have d : dot q x=0 := by rw [zn,mul_zero,add_zero] at eq; exact eq
      have en := energy q x
      change sq q*sq x=(dot q x)^2+(dot h x)^2 at en
      rw [d,zn] at en
      nlinarith only [en,mul_pos qp (xp x hx)]
    · have bridge : α=root x := mul_right_cancel₀ zn (by linarith only [eq,zero x zn])
      exact (avoid x hx (bridge ▸ ap)).ne bridge
  · intro x hx pos
    rw [formula]
    by_contra! neg
    have hn : dot h x<0 := by
      by_contra! z
      nlinarith only [neg,pos,mul_nonneg ap.le z]
    have zp := zero x hn.ne
    have rpos : 0<root x := by
      by_contra! r
      linarith only [zp,pos,mul_nonneg_of_nonpos_of_nonpos r hn.le]
    have mul := mul_lt_mul_of_neg_right (avoid x hx rpos) hn
    linarith only [mul,zp,neg]

end Erdos132.SweepNormal
#print axioms Erdos132.SweepNormal.normal
