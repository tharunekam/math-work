import lemmas.E1052Session941d.Row715.Final

/-!
Independent literal contracts for original H3 packet 715,
ordinary table index 447, base 14929, exponent 53.
Session: sess-20261214-0559-941d.
Copied from the immutable original signature at
61fa3e91347285df3e135ed9ecc204f34b9a0f56, independently of new proof types.
Original numerical certificates and contributor attribution are preserved.
-/

set_option autoImplicit false

namespace E1052Session941d.Row715Literal

theorem position_literal :
    _root_.WitegRejectedCover.ordinaryRows[447]? = some 14929 ∧
    _root_.WitegNumericInstructions.ordinaryCells[447]? = some 0x3bf7f5dd77ac01f6badbf5d5b6ebadf577680000eb6ed076b06eddf6fead01dddb5fd6b06dbfaac60f68ebd7b7edfbdfeae8eb68c7c0741f6ad021f569fe877efdfb5ffff56b803aebb410debbddbfab47faac6fbf7eaebdf7bd7ae8ffb5600febeb5f5707f5f5afab1f47adb77deaef7f5f58fd5efbed6fbfafedfd7bffef7bfedf5dbb7efbfedff7ab47baeedf6db7ddbab5b2f :=
  _root_.E1052Session941d.Row715.position

theorem accepted_literal :
    _root_.WitegNumericInstructions.test .ordinary 14929 0x3bf7f5dd77ac01f6badbf5d5b6ebadf577680000eb6ed076b06eddf6fead01dddb5fd6b06dbfaac60f68ebd7b7edfbdfeae8eb68c7c0741f6ad021f569fe877efdfb5ffff56b803aebb410debbddbfab47faac6fbf7eaebdf7bd7ae8ffb5600febeb5f5707f5f5afab1f47adb77deaef7f5f58fd5efbed6fbfafedfd7bffef7bfedf5dbb7efbfedff7ab47baeedf6db7ddbab5b2f = true :=
  _root_.E1052Session941d.Row715.accepted

theorem closed_literal :
    (_root_.WitegForest.searchMode 14929 53 .ordinary).unresolved = 0 :=
  _root_.E1052Session941d.Row715.closed

end E1052Session941d.Row715Literal
