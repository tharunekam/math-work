# Direct mirror bound by comparing the two end tags

Let `P(A) = −s + A − A² + A³`, where `s` is a primitive sixth root, and suppose `P(A)=η·conj(P(A))` for roots of unity `A,η`. This is the last off-grid third-site equation in absolute-minimal-core.md. The following argument replaces the Laurent-rank/partition step there.

Set `X=A^210`, `Y=η^210`. Mann's eight-term theorem applied to every minimal zero subsum implies that the sum of the left terms matches the sum of the right terms separately at every common 210th-power value. The ordered four tags on the left are `X^i`, and the ordered four on the right are `Y/X^j`, for `i,j=0,1,2,3`. Coefficients `−1, s, s⁻¹` disappear after taking the 210th power.

Assume that none of `X^1,…,X^6` is one. Then the seven powers from `X^0` through `X^6` are distinct, and each of the two tag lists is internally injective. Every nonzero left term must match a right term. The left tag at index zero gives `Y=X^u` for `0≤u≤3`. The left tag at index three gives `Y=X^(3+v)` for `0≤v≤3`. Uniqueness forces `u=3,v=0`. It follows that all four pairings are reversed. Equality of the actual terms in the first two pairs gives `−s=η/A³` and `A=−η/A²`. Multiplication by nonzero powers of `A` gives `s=1`, contrary to its order six.

Consequently `A^(210d)=1` for some integer `1≤d≤6`. As six divides 210, the same exponent annihilates `s`, so the joint conductor divides `210d`. The previous exact census covers all 22 candidate joint conductors. The generic two-row rigidity and its mirror application are in MannMirror.lean. Compiler acceptance of this source has not yet been attested.
