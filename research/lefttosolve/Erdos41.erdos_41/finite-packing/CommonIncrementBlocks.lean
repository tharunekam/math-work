module
prelude
public import AdditiveGrid2048
public import SmoothStretchCrossing
public import CubicIncrementRectangle

@[expose] public section
namespace Erdos41.CommonIncrementBlocks
open CrossingHorizon SmoothStretchCrossing

/-- In any rank window, all starts in its prescribed initial interval share
one interval of endpoints at which their forward differences beat the rank cube. -/
theorem rectangle (a : Nat → Nat) (rising : Increasing a)
    (unique : ListTripleBridge.Unique (fun x => ∃i,a i=x))
    (base t U V : Nat) (positive : 0<t) (fit : U+V≤t*17769884893) :
    ∃i,0<i ∧ base+U+i+V≤base+t*35202141973725 ∧
      ∀u v,u≤U → v≤V →
        ((base+U+i+v)-(base+u))^3<a (base+U+i+v)-a (base+u) := by
  let f := segment a (base+U)
  have ord : Increasing f := segment_increasing a rising (base+U)
  have inj (i j : Nat) (e : f i=f j) : i=j := by
    by_cases h : i<j
    · exact False.elim ((Nat.ne_of_lt (ord i j h)) e)
    · by_cases g : j<i
      · exact False.elim ((Nat.ne_of_lt (ord j i g)) e.symm)
      · omega
  obtain ⟨i,ip,hi,peak⟩ := AdditiveGrid2048.displaced t positive f inj
    (segment_unique a rising unique (base+U))
  have width : (2:Nat)^45+17769884893=35202141973725 := by decide +kernel
  have room : base+U+i+V≤base+t*35202141973725 := by
    rw [←width,Nat.mul_add]
    omega
  exact ⟨i,ip,room,CubicIncrementRectangle.rectangle_of_peak a
    (fun j k h => mono rising h) base i U V (t*17769884893) fit peak⟩

theorem square (a : Nat → Nat) (rising : Increasing a)
    (unique : ListTripleBridge.Unique (fun x => ∃i,a i=x))
    (base N : Nat) (large : 35202141973725≤N) :
    let h := (N/35202141973725*17769884893)/2
    ∃i,0<i ∧ base+h+i+h≤base+N ∧ ∀u v,u≤h → v≤h →
       ((base+h+i+v)-(base+u))^3<a (base+h+i+v)-a (base+u) := by
  let t := N/35202141973725
  let h := (t*17769884893)/2
  have tp : 0<t := (Nat.le_div_iff_mul_le (by decide : 0<35202141973725)).2
    (by simpa only [Nat.one_mul] using large)
  have fits : h+h≤t*17769884893 := by dsimp [h]; omega
  obtain ⟨i,ip,room,edges⟩ := rectangle a rising unique base t h h tp fits
  exact ⟨i,ip,Nat.le_trans room (Nat.add_le_add_left (Nat.div_mul_le_self N _) base),edges⟩

end Erdos41.CommonIncrementBlocks
#print axioms Erdos41.CommonIncrementBlocks.rectangle
#print axioms Erdos41.CommonIncrementBlocks.square
