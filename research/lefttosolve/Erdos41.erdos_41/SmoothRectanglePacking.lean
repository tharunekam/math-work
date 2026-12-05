module
prelude
public import SmoothStretchPacking

@[expose] public section
namespace Erdos41.SmoothRectanglePacking
open CrossingBoxes CrossingHorizon CrossingWindow CubicWindowPacking WideDyadicHarmonic SmoothStretchPacking

/-- Anchor-middle rank rectangles may be separated using either coordinate.
This supports independent translations of middle windows at different scales. -/
theorem budget (f : Nat → Nat) (inc : Increasing f)
    (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x)) (X : Nat)
    (ss : List Stretch) (nd : ss.Nodup) (ok : ∀s∈ss,Good f X s)
    (apart : ∀s∈ss,∀u∈ss,s≠u → ∀i j,s.anchors≤i → i<2*s.anchors → s.start≤j → j<s.start+s.middle →
      u.anchors≤i → i<2*u.anchors → u.start≤j → j<u.start+u.middle → False) :
    measure ss (fun s => s.anchors*s.middle*s.offsets)≤X+1 := by
  let ts := ss.flatMap triples
  have unique : ts.Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun s _ => distinct s,?_⟩
    apply List.Pairwise.imp_of_mem _ nd
    intro s u hs hu su x hx y hy eq
    obtain ⟨i,j,q⟩ := x
    subst y
    have a := triple_mem.mp hx
    have b := triple_mem.mp hy
    exact apart s hs u hu su i j a.1 a.2.1 a.2.2.1 a.2.2.2.1 b.1 b.2.1 b.2.2.1 b.2.2.2.1
  have law (z : Triple) (hz : z∈ts) :
      (row f z).valid (fun x => ∃i,f i=x) ∧ -(X:Int)≤(row f z).signedValue ∧ (row f z).signedValue≤0 := by
    obtain ⟨i,j,q⟩ := z
    obtain ⟨s,hs,hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨iA,iB,jA,jB,off⟩ := triple_mem.mp hz
    obtain ⟨pos,order,rt,cap,small,smooth⟩ := ok s hs
    obtain ⟨ij,jc,lo,hi⟩ := SmoothStretchCrossing.window f inc valid s.start s.middle s.offsets s.step
      i j q smooth (by omega) (by omega) (small i iA iB) jA jB rt off
    refine ⟨⟨⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,inc _ _ ij,inc _ _ jc⟩,?_⟩
    change -(X:Int)≤(f i:Int)+f j-f (crossing f (f i+f j)+q) ∧
      (f i:Int)+f j-f (crossing f (f i+f j)+q)≤0
    constructor <;> omega
  let code := fun z : Triple => (-(row f z).signedValue).toNat
  have token := CubicDeletionCode.injection ts (List.range (X+1)) code unique
    (fun z hz => by
      obtain ⟨_,lo,hi⟩ := law z hz
      apply List.mem_range.mpr; dsimp only [code]; omega)
    (fun x y hx hy eq => by
      obtain ⟨vx,lx,ux⟩ := law x hx
      obtain ⟨vy,ly,uy⟩ := law y hy
      apply identity inc
      apply signed_injective _ valid _ _ vx vy
      dsimp only [code] at eq
      omega)
  have total (ls : List Stretch) : (ls.flatMap triples).length=measure ls (fun s => s.anchors*s.middle*s.offsets) := by
    induction ls with
    | nil => rfl
    | cons s ls ih =>
      change (triples s++ls.flatMap triples).length=s.anchors*s.middle*s.offsets+measure ls (fun u => u.anchors*u.middle*u.offsets)
      rw [List.length_append,count,ih]
  change (ss.flatMap triples).length≤(List.range (X+1)).length at token
  simpa only [total,List.length_range] using token


end Erdos41.SmoothRectanglePacking
#print axioms Erdos41.SmoothRectanglePacking.budget
