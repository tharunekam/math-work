import FieldPrimitivePlane

namespace Erdos132.FieldReparam
open Erdos132.FourCoefficient (Closed equation)
open Erdos132.FieldSpoke (Model)
open Erdos132.FieldSpoke.PlaneFrame (Realizes)
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.FieldQuota (digit)
open Erdos132.FieldQuota.PairIndices (offset)

/-- Assemble the physical field chart without assuming its scale, root, or
ordered distance representation. The two polynomial premises are homogeneous
equations in the original, unnormalized squared radii of the measured core. -/
theorem realizes_from_homogeneous_core {h : Primitive} {r : Change} {m : Model}
    (raw : h.check r=true) (changed : r.check=true) (data : «matches» r m=true)
    (closed : ∀ v∈m.palette, Closed m.m v) (indexed : FieldQuota.PairIndices.paletteOK m=true)
    (four : m.palette.length=4) (x : Nat → Plane) (q : Nat → ℝ) (Z : ℝ)
    (positive : 0<q 0) (N : Nat)
    (fits : ∀ k<4, (r.oldPalette.getD k []).length≤(N+1)+1)
    (measure : ∀ i j, i<j → j<m.n → sqDist (x i) (x j)=q (digit m.word (offset m.n (i,j))))
    (factor : homogeneous Z (q 0) (h.factor.length-1) h.factor=0)
    (coord : ∀ k<4, homogeneous ((h.leading:ℝ)*Z) (q 0) (N+1) (r.oldPalette.getD k [])=
      (h.first:ℝ)*q k*(q 0)^N) :
    let s := q 0*(r.divisor:ℝ)/(h.first:ℝ)
    let t := ((h.leading:ℝ)*(Z/q 0)-(r.shift:ℝ))/(r.dilation:ℝ)
    0<s ∧ equation m.m t=0 ∧ Realizes m s t x := by
  let u := Z/q 0
  have root : eval u h.factor=0 :=
    dehomogenize_factor Z (q 0) positive.ne' (by omega) factor
  obtain ⟨vp,vanish,list⟩ := normalize_primitive_root raw changed data closed root
  have measurements (k : Nat) (hk : k<4) :
      eval ((h.leading:ℝ)*u) (r.oldPalette.getD k [])*q 0=(h.first:ℝ)*q k :=
    dehomogenize_coordinate positive.ne' (fits k hk) (coord k hk)
  obtain ⟨spos,scales⟩ := physical_palette positive raw vp list measurements
  exact ⟨spos,vanish,realizes_of_packed_measurements spos indexed four closed x q measure scales⟩

end Erdos132.FieldReparam
#print axioms Erdos132.FieldReparam.realizes_from_homogeneous_core
