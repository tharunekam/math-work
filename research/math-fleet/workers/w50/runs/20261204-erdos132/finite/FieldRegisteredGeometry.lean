import FieldTablesMeasured
import FieldRegisteredData
import FieldQuotaPhysicalPairs

namespace Erdos132.FieldTables
open Erdos132.FourCoefficient
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.FieldSpoke (Model)
open Erdos132.FieldSpoke.PlaneFrame
open Erdos132.FieldQuota (Root)
open OMA.S_erdos_132 (pairMultiplicity)

/-- The registered field chart conflicts with the exact upstream multiplicities.
One common physical enumeration supplies the quota for every radius group. -/
theorem exclude_registered_pairs (A sites : Finset Plane)
    (m : Model) (q : Root) (registered : Registered m q) (x : Nat → Plane)
    {s t D : ℝ} (positive : 0<s) (root : equation m.m t=0)
    (realizes : Realizes m s t x) (distinct : ∀ i<m.n, ∀ j<m.n, i≠j → x i≠x j)
    (site : ∀ p∈sites, Exterior m s t D x p) (nonempty : sites.Nonempty)
    (count : sites.card=11-q.size)
    (pairs : List (Plane × Plane)) (complete : (pairs++pairs.map Prod.swap).Perm A.offDiag.toList)
    (label : Plane × Plane → Nat) (radii : Nat → ℝ)
    (measured : ∀ k≤4, ∀ e∈pairs, label e=k ↔ dist e.1 e.2=radii k)
    (words outside : List Nat) (nodup : words.Nodup)
    (order : ∀ w, w∈words ↔ w∈sites.image (physicalWord m s t x))
    (partition : (FieldQuota.prefixColours q words++outside).Perm (pairs.map label))
    (budget : outside.length≤sites.card*(sites.card-1)/2)
    (rare : pairMultiplicity A (radii 4)≤7)
    (popular : ∀ k<4, 12≤pairMultiplicity A (radii k))
    (diameter : ∀ p∈sites, ∀ v∈sites, sqDist p v≤s*D) : False := by
  classical
  obtain ⟨fieldOK,quotaOK,linked,irr,bounds,special,short,bind⟩ := registered
  have counts (k) (hk : k≤4) : (pairs.map label).count k=pairMultiplicity A (radii k) :=
    FieldQuota.physical_count A pairs complete label k (radii k) (measured k hk)
  have data := FieldQuota.observed_of_all_pairs q words outside (pairs.map label) partition
    (by simpa only [counts 4 (by decide)] using rare)
    (fun k hk => by simpa only [counts k hk.le] using popular k hk)
  apply exclude_measured_extension sites outside nonempty m q x positive fieldOK quotaOK linked
    special short bind root irr realizes distinct site count budget _ bounds diameter
  intro h _ covers
  have same := FieldQuota.selected_perm sites (physicalWord m s t x) h.stars words covers nodup order
  constructor
  · simpa only [FieldQuota.observed_permutation q same] using data.1
  · intro k hk
    simpa only [FieldQuota.observed_permutation q same] using data.2 k hk

end Erdos132.FieldTables
#print axioms Erdos132.FieldTables.exclude_registered_pairs
