# Independent second Picard twist review

`second_picard_audit.py` checks the raw curve identities, both parity sums,
the degree-three isogeny, the resulting direct Fermat curve identities,
and all three cube differences with independent SymPy rational arithmetic.
It also verifies the six distinct positive primitive integer roots at
t=27 exactly. This is a two-column strip, not a nine-entry witness.

The integral basis argument in `picard_second_twist.md` uses the preceding
two-dimensional rational differential classification. The even and odd
primitive directions have map degrees 6 and 30. Their squarefree degrees
exclude integer division in their one-dimensional parity subgroups. For
any section R, R+tau(R) and R-tau(R) are integral multiples of these two
primitive directions. If those multipliers had opposite parity, the map
degree (6m^2+30n^2)/4 would not be an integer. They therefore have equal
parity and the displayed half-sum and half-difference form the full group.
The direct constant Fermat curve has no nonzero rational point fixed by
the cubic action, so no missing rational constant translation occurs.

This is an ordinary function-field basis proof and exact identity audit.
No Lean verification or completion of the root theorem is claimed.
