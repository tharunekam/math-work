import OMAStatements.S_mo_361229
import W29LeafReduced
import W29LeafPositiveBertini
import W29LeafPositiveCount
import W29LeafPositiveTransfer
import W29LeafArithmeticBertini
import W29LeafArithmeticCount
import W29LeafArithmeticSpecialization
import W29LeafArithmeticTransport
import W29LeafArithmeticTransfer

namespace W29Registered

/-- Compose the five registered implications with all nine independently proved hypotheses. -/
theorem profinite_completion_domain_transfer : type_of% @_root_.OMA.S_mo_361229.main :=
  _root_.OMA.R_mo_361229_R1.main
    _root_.W29LeafReduced.OMA.solution
    (_root_.OMA.R_mo_361229_R1_H2_R1.main
      _root_.W29LeafPositiveBertini.OMA.solution
      _root_.W29LeafPositiveCount.OMA.solution
      _root_.W29LeafPositiveTransfer.OMA.solution)
    (_root_.OMA.R_mo_361229_R1_H3_R1.main
      (_root_.OMA.R_mo_361229_R1_H3_R1_H1_R1.main
        (_root_.OMA.R_mo_361229_R1_H3_R1_H1_R1_H1_R1.main
          _root_.W29LeafArithmeticBertini.OMA.solution
          _root_.W29LeafArithmeticCount.OMA.solution)
        _root_.W29LeafArithmeticSpecialization.OMA.solution
        _root_.W29LeafArithmeticTransport.OMA.solution)
      _root_.W29LeafArithmeticTransfer.OMA.solution)

end W29Registered

#print axioms W29Registered.profinite_completion_domain_transfer
