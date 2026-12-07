import FieldTablesDiameter
import FieldSpokePlaneComplete

namespace Erdos132.FieldTables
open Erdos132.FourCoefficient
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.FieldSpoke (Model)
open Erdos132.FieldSpoke.PlaneFrame
open Erdos132.FieldQuota (Root RadiusClass)
open Finset

/-- The actual fifth-radius extension is incompatible with the diameter quota.
All per-point field recognition and all coefficient closure come from the
original 159 model declarations and the normalized Euclidean core. -/
theorem exclude_physical_core (sites : Finset Plane) (outside : List Nat)
    (nonempty : sites.Nonempty) (m : Model) (q : Root) (x : Nat → Plane)
    {s t D : ℝ} (positive : 0<s) (fieldOK : m.check=true) (quotaOK : q.check=true)
    (linked : agree m q=true) (special : Option (Nat × Nat))
    (cover : FieldSpoke.AnchorCover.check m special=true)
    (bind : FieldSpoke.AnchorCover.binding m special=true)
    (root : equation m.m t=0) (irreducible : Irreducible (modulusPoly m.m))
    (realizes : Realizes m s t x)
    (distinct : ∀ i<m.n, ∀ j<m.n, i≠j → x i≠x j)
    (site : ∀ p∈sites, Exterior m s t D x p)
    (injective : Set.InjOn (physicalWord m s t x) (sites : Set Plane))
    (count : sites.card=11-q.size)
    (outsideBudget : outside.length≤sites.card*(sites.card-1)/2)
    (frequencies : ∀ h∈q.groups, (∀ p∈sites, physicalWord m s t x p∈h.stars) →
      let ws := FieldQuota.selectedWords sites (physicalWord m s t x) h.stars
      FieldQuota.observed q ws 4≤7 ∧ ∀ k<4, 12≤FieldQuota.observed q ws k+outside.count k)
    {a b c : Nat} (atAnchor : q.anchor=(a,b,c))
    (an : a<m.n) (bn : b<m.n) (cn : c<m.n)
    (spokes : ∀ p∈sites,
      sqDist p (x a)=s*measuredSpoke m t D (physicalWord m s t x p) a ∧
      sqDist p (x b)=s*measuredSpoke m t D (physicalWord m s t x p) b ∧
      sqDist p (x c)=s*measuredSpoke m t D (physicalWord m s t x p) c)
    (diameter : ∀ p∈sites, ∀ v∈sites, sqDist p v≤s*D) : False := by
  have coeff := FieldSpoke.AnchorCover.coefficients cover
  let chart : Chart m s t x := ⟨positive.ne',root,irreducible,realizes,coeff.1,
    fun g hg => (coeff.2 g hg).1,fieldOK⟩
  have actual (i j) (hi : i<m.n) (hj : j<m.n) :
      sqDist (x i) (x j)=s*eval (FieldSpoke.edge m i j) t := by
    have h := (realizes i hi j hj).2
    change eval (FieldSpoke.edge m i j) t=sqDist (x i) (x j)/s at h
    simpa only [mul_comm s] using (div_eq_iff positive.ne').mp h.symm
  exact exclude_normalized_family sites (physicalWord m s t x) outside nonempty m q
    fieldOK quotaOK linked positive root irreducible coeff.2
    (fun p hp => every_exterior_recognized positive chart (site p hp) distinct special cover bind)
    injective count outsideBudget frequencies atAnchor _ _ _ (actual a b an bn)
    (actual a c an cn) (actual b c bn cn) spokes diameter

end Erdos132.FieldTables

#print axioms Erdos132.FieldTables.exclude_physical_core
