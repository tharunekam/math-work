import FleetHelpers.WordRelabelFinite
import FleetHelpers.WordRelabelCorpus

namespace FleetHelpers.WordRelabelCorpus
open FleetHelpers.WordRelabel FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies

/-- Every member of a checked batch gives a bijection of the actual vertex types
and an equality between the canonical finite hypergraphs. -/
theorem registered {n : Nat} {rs : List Entry} (h : Verified n rs) {r : Entry} (hr : r ∈ rs) :
    Function.Bijective (permFn n (permutation (n+1) r.word)) ∧
    relabel (permFn n (permutation (n+1) r.word))
      (extend (family n r.base) (pairFamily n r.link)) = family (n+1) r.target :=
  WordRelabelFinite.registered_relabel n r.base r.link r.target r.word (h r hr)

end FleetHelpers.WordRelabelCorpus
