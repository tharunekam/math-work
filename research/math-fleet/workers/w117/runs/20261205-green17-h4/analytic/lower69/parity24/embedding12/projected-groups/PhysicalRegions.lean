import AllProfileMaps
import MergeCatalogueRegions

/-! Any completed regional catalogue excludes the same sparse assignment in either original parity. -/
namespace Green17Projected.Registry
open Green17Embed12 Green17Embed12.Catalogue
open Green17FirstZero.Region

theorem forbid_original_region (bucketsOK : AllBuckets) (known : List Nat)
    (classification : CoversRegion profiles known) (f : Nat → Bool) (m : Coloring f)
    (endEven : f 276=false) (endOdd : f 277=false) :
    (Green17FirstZero.population (half f 0) 139=12 → ¬Prefix (half f 0) known) ∧
    (Green17FirstZero.population (half f 1) 139=12 → ¬Prefix (half f 1) known) := by
  constructor
  · intro count front
    obtain ⟨p,member,shape⟩:=classification (half f 0) (half_local f m 0 (by decide)) count endEven front
    exact (every_shape bucketsOK p member).1 f m
      (by simpa only [Pinned,Identifies,half,Nat.add_zero] using shape)
  · intro count front
    obtain ⟨p,member,shape⟩:=classification (half f 1) (half_local f m 1 (by decide)) count endOdd front
    apply (every_shape bucketsOK p member).2 (reflect f) (reflect_model f m)
    apply mirror_pinned
    intro i fit
    simpa only [mirror_mem p i fit,half] using shape i fit

#print axioms forbid_original_region
end Green17Projected.Registry
