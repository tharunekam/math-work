# Complete root-class-four exclusion for coefficient two

Let F(c)=c(c²−1)(c²−4). A positive length-five equal-LCM pair with
F(y)=2F(x) cannot have sextic root class 4 in the established ordering.
This is an all-height mathematical/CAS exclusion. Root class 7, which
contains the overlapping centers (7,8), remains unresolved. The full
coefficient-two case and the original arbitrary-length problem are open.

The global rank-four Jacobian supplies a complete coefficient quotient
modulo 24. Compatible halves in all 15 quartic curves share the same six
root-field signs. Exhaustive dyadic squareclass and logarithm calculations
leave two matching masks; eight complete finite Jacobian reductions leave
neither. The independent implementation regenerates all signed disks,
local root squares, logarithms, flags, group orders and finite intersections.

* [Full proof](../descent/sources/general/ratio2/twist4-certificate/TWIST4_EXCLUSION.md)
* [Rank argument](../descent/sources/general/ratio2/twist4-certificate/JACOBIAN_RANK.md)
* [Independent review](../descent/sources/c/ratio2-twist4-review/INDEPENDENT_REVIEW.md)
* [Primary replay receipt](../descent/sources/root/twist4-replay/receipt.json)
* [Independent replay receipt](../descent/sources/root/twist4-independent-replay/receipt.json)
* [Checkpoint review](../descent/CHECKPOINT_TEN_REVIEW.md)

The primary agent ran both source-only replays, with exit zero, empty stderr
and exact frozen output matches. No global rank bound for a degree-fifteen
elliptic curve, finite height cutoff, or unexecuted external script is used
in this exclusion. The proof is not end-to-end Lean formalized.
