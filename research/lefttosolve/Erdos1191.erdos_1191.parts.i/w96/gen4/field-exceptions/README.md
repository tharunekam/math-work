# The complete horizon-ten field certificate

The input is the coefficient-one 1,025-mark witness with SHA-256 `832fd9e44b15898788c8d04000a713ca61f97bc3fc66fbeef98c45757fb25aed`. The regular field graph accounts for 491,536 unordered sums. The remaining 34,289 sums have at least one exceptional endpoint.

For every exceptional mark and every input mark, the verifier checks the index of the sum in a strictly increasing key table and the smaller of the two integer marks at that index. Equality of sums forces equality of indices, then equality of smaller marks, and hence equality of unordered pairs. It also tests the field decoder to exclude regular representations of that sum. Checking both directions when both endpoints are exceptional gives 34,850 directed row checks. The method covers doubles.

The generator checks every indexed pair in Python, reconstructs the field tables from the regular Lean packet, checks every exceptional sum against those tables, and writes nine Lean modules. The Lean control exercises all-exceptional pairs on `{0,1,3}`. The H10 job validates this control before the concrete packet, and writes separate compiler and axiom receipts for the key ordering, six groups of exceptional rows and final theorem. The final theorem targets coefficient one through horizon ten in the existing W69Compact formulation. Its pinned kernel verdict is pending at this checkpoint.

The H15 integer field witness has 7,900,937 exceptional sums. A direct expansion of these index tables would require at least 50 MB of raw packed integers before decimal encoding, proof scripts and compiler overhead. This packet covers H10. No H15 index table was emitted.
