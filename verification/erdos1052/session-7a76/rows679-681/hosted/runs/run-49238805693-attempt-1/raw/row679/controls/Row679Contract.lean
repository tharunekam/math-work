import lemmas.E1052Session7a76.Row679.Final

/- Independent literal contract from original source at 61fa3e91347285df3e135ed9ecc204f34b9a0f56.
   Reviewer /root/audit_swarm; session sess-20261214-0603-7a76.
   Candidate declarations occur only on proof right-hand sides. -/

namespace E1052Session7a76.Row679Review
open WitegForest WitegNumericInstructions WitegRejectedCover

theorem position_exact : sixHoleRows[58]? = some 19477 ∧
    sixHolesCells[58]? = some 0x1ef6bed60036d60275dd5b7fbed01eb001f56d76bbaf6e8eddf5adeffbedff7ab401eb1d5e80003a00ea3a31d689effaffffbfffeeadd63b6bb407dada36087dbab683fffdbfed68ff5ffff6adffb6eadb7d5d776ffb406ee8d689effbed6f5f68eb7477d6d7daf7af7bbdb7fdbec7577ddefaba803dafbeaff6dd5f56ed36 :=
  E1052Session7a76.Row679.position

theorem accepted_exact : test .sixHoles 19477 0x1ef6bed60036d60275dd5b7fbed01eb001f56d76bbaf6e8eddf5adeffbedff7ab401eb1d5e80003a00ea3a31d689effaffffbfffeeadd63b6bb407dada36087dbab683fffdbfed68ff5ffff6adffb6eadb7d5d776ffb406ee8d689effbed6f5f68eb7477d6d7daf7af7bbdb7fdbec7577ddefaba803dafbeaff6dd5f56ed36 = true :=
  E1052Session7a76.Row679.accepted

theorem closed_exact : (searchMode 19477 53 .sixHoles).unresolved = 0 :=
  E1052Session7a76.Row679.closed

end E1052Session7a76.Row679Review
