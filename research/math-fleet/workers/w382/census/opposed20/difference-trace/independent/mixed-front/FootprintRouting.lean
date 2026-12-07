import MixedBlockCut

namespace Erdos142Interval90.MixedBlockCut
open Erdos142Interval90.OpposedDifferences

def seedSites (left near : Nat) : List Nat :=
  ((List.range 45).filter left.testBit) ++
    ((List.range 22).filter near.testBit).map (fun j => 45+j)

theorem seed_present {w left near : Nat}
    (leftSites : ∀ i < 45, left.testBit i = w.testBit i)
    (nearSites : ∀ j < 22, near.testBit j = true → w.testBit (45+j) = true) :
    included w (seedSites left near) := by
  intro p hp
  rcases List.mem_append.mp hp with l | r
  · have h := List.mem_filter.mp l
    exact (leftSites p (List.mem_range.mp h.1)).symm.trans h.2
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp r
    have h := List.mem_filter.mp hj
    exact nearSites j (List.mem_range.mp h.1) h.2

/-- A positive 22-site footprint is covered when the indicated verified local
cuts bound every free extension by nineteen right-hand points. -/
def CertifiedFootprint (seed : List Nat) : Prop :=
  ∃ n f : Block, n.slots ++ f.slots = (List.range 45).map (fun i => 45+i) ∧
    n.valid seed = true ∧ f.valid seed = true ∧ n.limit+f.limit ≤ 19

theorem route_positive_footprint {w left : Nat} {footprints : List Nat}
    (free : ∀ a d, ¬Window w a d)
    (leftSites : ∀ i < 45, left.testBit i = w.testBit i)
    (hasFootprint : ∃ near ∈ footprints,
      ∀ j < 22, near.testBit j = true → w.testBit (45+j) = true)
    (resolved : ∀ near ∈ footprints, included w (seedSites left near) →
      CertifiedFootprint (seedSites left near) ∨ rightCount w ≤ 19) :
    rightCount w ≤ 19 := by
  obtain ⟨near,member,inside⟩ := hasFootprint
  have known := seed_present leftSites inside
  rcases resolved near member known with cert | done
  · obtain ⟨n,f,part,cn,cf,limit⟩ := cert
    exact Nat.le_trans (paired_bound free known n f part cn cf) limit
  · exact done

#print axioms route_positive_footprint
end Erdos142Interval90.MixedBlockCut
