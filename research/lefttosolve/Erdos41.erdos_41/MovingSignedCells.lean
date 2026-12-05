module
prelude
public import CrossingWindow

@[expose] public section
namespace Erdos41.MovingSignedCells
open CrossingHorizon CrossingWindow

/-- Each complete cell in a value interval contains a row entry whenever
the successive gaps traversing that interval are at most the cell width. -/
theorem cell (f : Nat → Nat) (inc : Increasing f) (a b x H D t : Nat) (dp : 0<D)
    (left : f a≤x) (right : x+H≤f b) (inside : t<H/D)
    (gaps : ∀j,a≤j → j<b → f (j+1)≤f j+D) :
    let L := x+t*D
    let c := crossing f (L+1)
    a<c ∧ c≤b ∧ L<f c ∧ f c≤x+(t+1)*D := by
  let L := x+t*D
  let c := crossing f (L+1)
  have pay := (Nat.le_div_iff_mul_le dp).mp inside
  change (t+1)*D≤H at pay
  rw [Nat.succ_mul] at pay
  have hi : L+1≤f b := by dsimp only [L]; omega
  have hit := crossing_spec (f:=f) (t:=L+1) ⟨b,hi⟩
  change L+1≤f c ∧ ∀j,L+1≤f j → c≤j at hit
  have cb := hit.2 b hi
  have ac : a<c := by
    apply Classical.byContradiction
    intro bad
    have ord := mono inc (i:=c) (j:=a) (by omega)
    dsimp only [L] at hit; omega
  have prev : f (c-1)≤L := by
    apply Classical.byContradiction; intro no
    have too := hit.2 (c-1) (by omega); omega
  have step := gaps (c-1) (by omega) (by omega)
  rw [show c-1+1=c by omega] at step
  change a<c ∧ c≤b ∧ L<f c ∧ f c≤x+(t+1)*D
  refine ⟨ac,cb,hit.1,?_⟩
  rw [Nat.succ_mul]
  dsimp only [L] at prev; omega

def Good (f : Nat → Nat) (H m D : Nat) :=
  0<m ∧ 0<D ∧ H≤f (2*m) ∧ 2*f (4*m)≤f (8*m) ∧
  ∀j,2*m≤j → j<8*m → f (j+1)≤f j+D

def low (f : Nat → Nat) (H m a b : Nat) := f (2*m+a)+f (3*m+b)-H
noncomputable def last (f : Nat → Nat) (H m D a b t : Nat) :=
  crossing f (low f H m a b+t*D+1)

theorem pair_cell (f : Nat → Nat) (inc : Increasing f) (H m D a b t : Nat) (good : Good f H m D)
    (am : a<m) (bm : b<m) (tr : t<H/D) :
    let i := 2*m+a
    let j := 3*m+b
    let c := last f H m D a b t
    i<j ∧ j<c ∧ c≤8*m ∧ low f H m a b+t*D<f c ∧ f c≤low f H m a b+(t+1)*D ∧
      f c≤f i+f j ∧ f i+f j-f c<H := by
  let i := 2*m+a
  let j := 3*m+b
  let x := low f H m a b
  let c := last f H m D a b t
  have small := mono inc (i:=2*m) (j:=i) (by dsimp only [i]; omega)
  have ci := mono inc (i:=i) (j:=4*m) (by dsimp only [i]; omega)
  have cj := mono inc (i:=j) (j:=4*m) (by dsimp only [j]; omega)
  obtain ⟨_,dp,before,after,steps⟩ := good
  have offset : x+H=f i+f j := by change f i+f j-H+H=f i+f j; omega
  have start : f j≤x := by omega
  have end_ : x+H≤f (8*m) := by omega
  obtain ⟨jc,cb,lo,hi⟩ := cell f inc j (8*m) x H D t dp start end_ tr
    (fun k a_ b_ => steps k (by dsimp only [j] at a_; omega) b_)
  change j<c at jc; change c≤8*m at cb
  change x+t*D<f c at lo; change f c≤x+(t+1)*D at hi
  have paid := (Nat.le_div_iff_mul_le dp).mp tr
  change (t+1)*D≤H at paid
  change i<j ∧ j<c ∧ c≤8*m ∧ x+t*D<f c ∧ f c≤x+(t+1)*D ∧ f c≤f i+f j ∧ f i+f j-f c<H
  exact ⟨by dsimp only [i,j]; omega,jc,cb,lo,hi,by omega,by omega⟩

theorem distinguish {x D t u v : Nat} (lt : x+t*D<v) (ht : v≤x+(t+1)*D)
    (lu : x+u*D<v) (hu : v≤x+(u+1)*D) : t=u := by
  by_cases left : t<u
  · have sep : (t+1)*D≤u*D := Nat.mul_le_mul_right D left; omega
  · by_cases right : u<t
    · have sep : (u+1)*D≤t*D := Nat.mul_le_mul_right D right; omega
    · omega

end Erdos41.MovingSignedCells
#print axioms Erdos41.MovingSignedCells.cell
#print axioms Erdos41.MovingSignedCells.pair_cell
#print axioms Erdos41.MovingSignedCells.distinguish
