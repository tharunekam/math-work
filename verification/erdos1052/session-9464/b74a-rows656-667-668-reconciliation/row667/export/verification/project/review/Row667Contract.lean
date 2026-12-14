import lemmas.E1052SessionB74a.Row667.Final

/-!
# Independent literal contract for original Erdos 1052 packet row 667

Session sess-20261214-0559-b74a.
These three statements come from the unchanged original
CellOrdinary23021.lean at 61fa3e91347285df3e135ed9ecc204f34b9a0f56.
They refer directly to original definitions and the complete packed cell;
no candidate-defined target or state alias occurs in an expected type.

Original Witeg/d425/324f/ced9/f2f3 and inherited mathematical authorship is
preserved. This file asserts no other row, registered H3, or root conclusion.
-/

set_option autoImplicit false

namespace E1052SessionB74a.Row667Review

theorem position_exact :
    WitegRejectedCover.ordinaryRows[770]? = some 23021 ∧
      WitegNumericInstructions.ordinaryCells[770]? = some
        0xfeda00f5fbf57ef57f7ab7fd5fafeae03feb77d134ebdaffbfffeabb6bb7fd6dbdfbfbffefebffed407df576b6dd75d6bab6dd7768eb68c07db68f5fadb6fd6fadbead3adeb471dd5aeff56bb76ed6edbefebfb7783affabdfb68360ebd06f5fd5fff7ffedbeddbdefab476d01bef6d75f6c7b5d6eaeadd32 :=
  E1052SessionB74a.Row667.position

theorem accepted_exact :
    WitegNumericInstructions.test WitegForest.Mode.ordinary 23021
        0xfeda00f5fbf57ef57f7ab7fd5fafeae03feb77d134ebdaffbfffeabb6bb7fd6dbdfbfbffefebffed407df576b6dd75d6bab6dd7768eb68c07db68f5fadb6fd6fadbead3adeb471dd5aeff56bb76ed6edbefebfb7783affabdfb68360ebd06f5fd5fff7ffedbeddbdefab476d01bef6d75f6c7b5d6eaeadd32 = true :=
  E1052SessionB74a.Row667.accepted

theorem closed_exact :
    (WitegForest.searchMode 23021 53 WitegForest.Mode.ordinary).unresolved = 0 :=
  E1052SessionB74a.Row667.closed

end E1052SessionB74a.Row667Review
