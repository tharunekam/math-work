# Exclusion of the mixed low-row histogram

Consider an admissible E127/H3 template on twelve vertices with three disjoint holes. Assume its outgoing degrees consist of one each of 1, 2, 3 and 4 and eight copies of 5. The isolated-pair packet proves that any pair incident with a hole-isolated vertex has ordinary codegree at most six. Such a pair belongs to at least four forks.

Write a, b, c and e for the vertices with row sizes 2, 4, 3 and 1, and let P be the eight vertices of row size 5. A supported vertex belongs to 22 forks and an isolated vertex to 24. For any vertex v, its incident fork count equals choose(d_v,2) plus the sum of d_u-1 over incoming arcs u to v.

## Forced low-row relations

Only the rows at a and b contribute odd values d_u-1. Since all incident fork counts are even, parity forces b to point to a, and precisely one of a and b to point to c. At each vertex in P and at e, the incoming indicators from a and b are equal.

Let epsilon indicate that e receives from both a and b, and let k be the number of vertices in P receiving from both. The row-size equations are
k+epsilon+1[a points to c]=2
and
k+epsilon+1+1[b points to c]=4.
They imply that b points to c and a does not, while k=2-epsilon.

Thus the row at a is a two-element set R in P union {e}, and the row at b is R union {a,c}.

The incident fork counts at both b and c have the form 6+4m. Both are therefore supported, and each receives from exactly four vertices of P.

## Remaining fork congruences

The vertex c points to a exactly when a is supported, and it points to e exactly when e is supported. It points to a vertex of P exactly when that vertex is isolated. Since c has row size three and there are three isolated vertices altogether, exactly one of a and e is isolated.

For every y in P, the number of its incoming arcs from P is 3-1[y in R].

If a is isolated, its incoming count from P is five and c does not point to a. For any y in P outside R, neither low even row provides a common predecessor, and the row at e cannot point to two vertices. At most three common predecessors remain, all in P. A blank pair ay would therefore belong to at most three forks. Since a also does not point to y, every such y must point to a. There are 6+epsilon of them, exceeding the available five incoming arcs.

If e is isolated, its incoming count from P is 6-epsilon and c does not point to e. When epsilon is one, all seven vertices of P outside R must point to e. A blank pair has at most three forks, and an arc from e contributes zero additional endpoint forks because d_e=1. This contradicts its incoming count five.

When epsilon is zero, neither a nor b points to e. The same common-predecessor bound applies to every vertex of P, including those in R. All eight must point to e, contradicting its incoming count six.

The histogram is impossible.

## Arithmetic replay and provenance

verify.js exhausts the parity-induced degree equations, all high-row congruences, and the four final support-status cases. Each case has a strictly positive incoming-count contradiction.

The pair and row prerequisites are in tree 8716f58e42b84f5b24dbe5f7b17433af47b0425e, published at commit 4bec87ce19ad3ab9a4a188b0db378e68911c4e8b. The combinatorial argument was independently reviewed by the checks agent.

The arithmetic replay completed in JavaScript V8. Lean formalization is pending.
