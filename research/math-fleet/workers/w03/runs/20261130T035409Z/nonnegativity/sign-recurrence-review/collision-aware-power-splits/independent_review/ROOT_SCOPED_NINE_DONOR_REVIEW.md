# Scoped root review of the complete nine-donor obstruction

**PASS for the reviewed algebra and independently reproduced arithmetic.**
This is not the sole independent whole-packet approval: root checked the
proposed scalar balance before the author froze the packet. That contribution
is disclosed in the source. The coordinator supplies the separate
noncontributor review.

The frozen source is `COLLISION_AWARE_SPLIT_OBSTRUCTION.md`, SHA256
`d68d676eab175b26871988a3470914dece26197be3484f27317aa7c5788070ab`.
The source and its checker were not edited.

## The complete family and the general formulas

The parameter b ranges over distinct part values of the source after removing
one marked one. Repeated labelled copies do not create different partitions.
The restriction \(1\le a<p/2\) retains one representative of each unordered
split of the odd prime p. For the stated source these rules give exactly
three choices of b and three choices of a.

Removing the part pb changes its multiplicity factorial by \(m_b\).
The two new p-multiples contribute precisely the factors
\(m_a(\nu-b)+1\) and \(m_{p-a}(\nu-b)+1\). The two non-p parts cannot
collide with them or each other. This proves the displayed denominator
ratio with both collision factors retained. Both collision counts cannot
be positive because their two part sizes would already sum to p, exceeding
the sum of the remaining source profile.

The inverse reconstruction identifies b as the gcd of the two parts not
divisible by p, identifies a as the smaller quotient, and removes one
occurrence of each new p-multiple. It works when other equal copies
remain. It recovers the original unlabelled profile and both parameters,
so the family has no repeated donor.

At an odd prime not equal to p, the two incidence formulas in the source
follow by counting the removed pb and the four new parts. A local sign
changes exactly in the two displayed, disjoint cases: old incidence one
hit by the split, or an old incidence at least two at a prime dividing b
which misses the split. Prime two gains two incidences and has unchanged
factor; prime p retains its even incidence count. Thus the exact parity
criterion is necessary and sufficient. Requiring no sign changes is only
a sufficient restriction and is not imposed on this exhaustive example.

## Exact independent replay

`ROOT_replay_nine_donors.py` uses the closed prime-power Ramanujan
cases. The author uses the divisor/Mobius definition. It imports no author
code. Every prime through 91 is included, with the actual exponent
\(v_p(91)+1\), and the squarefree restriction is separately evaluated.

The replay reproduces both source weights, all nine contribution ratios,
all factorial corrections, all recoveries, and each local sign. The nine
partitions are distinct. Exactly three weights are positive, all with a=2;
their ratio sum is \(637/1200\). Therefore their sum is the maximum
over every available donor subset, not just over the congruence-selected
subset from the fixed-excess theorem.

The resulting exact maxima are
\[
w_{91}(\lambda)+\sum_{\text{positive donors}}w_{91}(\rho)
=-75989/11616998400<0,
\]
and
\[
s_\mu+\sum_{\text{positive donors}}w_{91}(\rho)-L_\mu
=-127439/11616998400<0.
\]
Their difference is exactly \(L_\mu/p^2=1/225792\), consistent with
the source power correction.

These facts refute a theorem asserting that this source can always pay its
loss using a subset of this particular paired-split family at every balanced
prime pair. They do not refute an eventual theorem with a threshold, a larger
refinement family, a cross-source payment, or the sign of the complete
coefficient. Neither e91 nor a full logarithmic-order group was evaluated.
No catalogue-index search or Lean check occurred.

