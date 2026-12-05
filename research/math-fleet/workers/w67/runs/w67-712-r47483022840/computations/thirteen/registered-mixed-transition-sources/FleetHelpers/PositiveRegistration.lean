import FleetHelpers.OrderThirteenAssembly
import FleetHelpers.PositiveLinks
import FleetHelpers.RosterAlignment
import FleetHelpers.WordRelabelFinite

namespace FleetHelpers.PositiveRegistration

open FleetHelpers.WordRelabelCorpus FleetHelpers.MaskFamilies FleetHelpers.RegisteredLinks
open FleetHelpers.OrderThirteenAssembly FleetHelpers.PairClassificationCohort

/-- The checked parent/link lookup supplies both the correct native word and
the indexed target. The finite permutation theorem supplies its actual map. -/
theorem registered_of_supported {rows : List Parent} {targets : List Nat} {trace : List Entry}
    (lookup : PositiveLinks.Supports rows targets trace) (checked : Verified 12 trace) :
    RegisteredPositives rows targets := by
  intro p hp a ha
  obtain ⟨r,hr,base,link,idx⟩ := lookup p hp a ha
  obtain ⟨bij,transport⟩ := WordRelabelFinite.registered_relabel 12 r.base r.link r.target r.word (checked r hr)
  refine ⟨r.childId,r.target,Equiv.ofBijective _ bij,idx,?_⟩
  change relabel (permFn 12 (WordRelabel.permutation 13 r.word))
    (extend (family 12 p.mask) (pairFamily 12 a)) = family 13 r.target
  simpa only [base,link] using transport

/-- The folded 138-case terminal certificate uses different labels on 108 classes.
Composition moves the verified positive extensions to these exact labels. -/
theorem change_roster {rows : List Parent} {old new : List Nat}
    (maps : RegisteredPositives rows old) (alignment : RosterAlignment.Aligned 12 old new) :
    RegisteredPositives rows new := by
  intro p hp a ha
  obtain ⟨idx,b,π,lookup,grow⟩ := maps p hp a ha
  obtain ⟨j,c,word,found,equal | word_ok⟩ := alignment b (List.mem_of_getElem? lookup)
  · exact ⟨j,c,π,found,equal ▸ grow⟩
  · obtain ⟨σ,relabelled⟩ := WordRelabelFinite.family_transport 12 b c word word_ok
    refine ⟨j,c,π.trans σ,found,?_⟩
    change relabel (σ ∘ π) (extend (family 12 p.mask) (pairFamily 12 a)) = _
    rw [← relabel_comp,grow,relabelled]

#print axioms registered_of_supported
#print axioms change_roster
end FleetHelpers.PositiveRegistration
