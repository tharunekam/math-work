# Compact14 source reuse and offline recovery

Session sess-20261214-0605-46fb. This note is reconstructed from the completed
pre-outage audit, not an exact-byte copy of its former prose. The six Lean
sources and the four proposed harness files were recovered byte-for-byte and
independently matched to their recorded SHA256 values.

## Immutable generic closure

Source commit: 054d3f13d80b9859cacafd919109bc2f60791f3b. Preserve the original
E128Session1a4f namespace and attribution to session1a4f, session82f0,
W9061604/W160/W17 and the graph authors. The six modules, in order, are
CompactSelection, Compact.Algebra, Compact.Capacity, Compact.Half,
Compact.Certificate and Compact.Tree. The source archive manifest records every
original path, commit, Git blob, byte count and SHA256.

The peer receipt at verification/erdos128/session-1a4f/verification/generic/
attempt01/verdict.json reports seven strict compilation/separate native checker
pairs, six named axiom audits, and the exact same Lean4.33.1, FC9097 and Mathlib0df
toolchain pins. No compiled objects were copied. Sources must be rebuilt in our
hosted closure; this is separate-process native replay, not a --fresh traversal
of every imported Mathlib object.

## Exact assumptions and endpoints

All generic weights have type Fin14 → Real. A Graph is an integer adjacency
matrix with symmetry and zero diagonal; there is no D0 graph/domain assumption.
A LinearSystem r has integer rows A and integer beta; Holds w means
sum_i (40*A[j,i]-beta[j])*w[i] ≥ 0 for every row. Mass need not be one.

Good g w means there exists t with 0≤t_i≤w_i, mass(t)=mass(w)/2, and
energy(g,t)≤mass(w)^2/25. Energy uses the ordered quadratic adjacency sum.

leaf_sound takes a concrete CheckLeaf, nonnegative weights, and Holds w,
and proves Good g w. tree_sound takes CheckTree and the same weight/system
hypotheses and proves Good g w. Tree splits append (A,beta) and (-A,-beta)
in their two children; real linear order covers both sides. No open leaf exists.

A Half selects a bitmask and fills a pivot outside that mask to half of total
mass. Its two signed capacity duals prove selected mass≤half and selected
mass plus pivot≥half. Dual row coefficients are nonnegative and mass coefficient
is free. Leaf residuals use nonnegative facet products, arbitrary integer linear
squares with nonnegative weights, and positive half weights summing to den.

The exact integer residual is:
3200*den -25*sum(productWeight*symProd(facetL,facetR))
          -40000*sum(squareWeight*symProd(normal,normal))
          -40000*sum(halfWeight*energy2(graph,half)).
Its 196 entries must be nonnegative. quad(energy2,w)=2*energy(graph,takeHalf(w)).

## Rational D2 conversion

D2 coordinates represent labels [0,1,2,3,4,5,6,7,8,9,10,11,12,14].
The original graph has33 undirected edges. Oriented base order is21 negative
maximal-independent-set rows, selected core0..7, then w0-w5≥0, totaling23rows.

For each rational row a_j·w≥b_j*mass(w), choose
q_j=denominator(40*b_j)>0, A_j=q_j*a_j, beta_j=40*q_j*b_j.
The corresponding generic facet equals40*q_j*(a_j-b_j*1).
Coordinate facets have q=1. Product coefficient p on facets l,r must become
p/(q_l*q_r); square and half coefficients are unchanged. Clear all adjusted
denominators with a positive common D.

For a capacity dual, source index0 is mass multiplier mu; index j+1 is lambda_j.
Choose positive delta clearing mu and lambda_j/q_j, and emit
massCoeff=delta*mu, coeff_j=delta*lambda_j/q_j, row_j=j, den=delta.
Low/high integer thresholds are-20/+20. This preserves every component slack
and bound gap. Rational branch thresholds need this scaling: inspected search
cuts had denominators872741,872758,324732,768715,982848,686759 and718222.

For exact arithmetic review, residual/(80000*D) equals the symmetric rational
residual matrix. A combined-monomial representation uses factor80000*D on
diagonal coefficients and40000*D off diagonal. Validate every196 entries and
both duals for every half; arithmetic replay does not imply Lean acceptance.

The existing ordinary-data reference emitter is
verification/erdos128/session-82f0/review/compact-checker/generate_data.py.
It supports squares and exact round-trips but is fixed to13vertices, alpha3/8,
one leaf and RHS multiples of1/40; those restrictions must be replaced.

The first selected actual fixture is exact-sos/fixtures-first17/leaf-00014.json,
SHA256710c728c2e269b1af9bf83f0d4e647ac4f5c718417dd02c41c756eb80ce5e8f5:
61products,5halves,1square,9signed branch rows,32total rows. Its endpoint must
retain the exact conditional system/Holds premise. It is not the full D2 donor.

## Inactive harness proposal

compact14-draft/schema.py, freeze.py, run.py and compact14.json match the exact
pre-outage tested/reviewed versions. The optional profile is
compact14_1a4f_054d3f13. Only its six fixed archived files may use preserved peer
module names. The allowlist itself is SHA256-pinned. Five fixed generic theorem
audits are mandatory. Generated modules retain the owned46fb namespace/path
gate. Existing requests without the profile remain unchanged.

Only root may apply a future activation. A new committed spec and fresh frozen
request are required; the existing Reflection/TwoRows request is preserved.
All runtime identity, source/object binding, strict synchronous compilation,
separate kernel replay, literal contract, named axiom checks and deadlines remain.

The proposed profile and generic semantics do not supply a concrete complete
D2 tree. The required sequence remains graph/energy/mass bridges, base rows
from original hypotheses, a complete CheckTree, tree_sound, reflection removing
orientation, and the original conditional two-row transfer.
