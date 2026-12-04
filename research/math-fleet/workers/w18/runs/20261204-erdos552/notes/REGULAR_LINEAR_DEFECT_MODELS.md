# Regular graphs with linear defect: an exact model and a structural exclusion

Date: 2026-12-04 UTC. Worker w18. Paper derivations only; no new Lean claim.

This note distinguishes a genuine global obstruction on a specified defect
structure from an unjustified exclusion of all regular graphs. It does not
resolve Erdős 552(ii), nor the specific regular case N=t^2-k^2+1.

## 1. An infinite family with defect degree t-2

Let q be a power of two. On V=F_q^2 minus the zero vector, join u and v when

    u_1 v_2 + u_2 v_1 = 1.

This is a simple undirected graph: the form is symmetric in characteristic
two and its value on (u,u) is zero. Every nonzero u has exactly q neighbors,
because the displayed equation is one nonzero linear equation in two field
coordinates, and the zero vector is not a solution. Thus

    N=q^2-1,       degree_G=q.

If u,v are linearly independent, the two common-neighbor equations have
exactly one solution. If v=c*u with c nonzero and c!=1, those equations are
inconsistent. In particular, the graph is C4-free.

Consequently its zero-codegree graph E is exactly the disjoint union of
q+1 cliques, each on the q-1 nonzero vectors in a one-dimensional subspace.
Its degree is q-2. This provides infinitely many actual regular graphs
with constant order offset and linear defect:

    t=q,       N=t^2-1,       degree_E=t-2.

The constant 2 is not k^2 for an integer k. This construction therefore
does not answer existence at N=t^2-k^2+1. It does refute any blanket claim
that constant-offset, linear-defect regular graphs are excluded by trace
or integrality considerations.

### Full spectrum

Each vertex has one neighbor in every other one-dimensional subspace and
none in its own. Thus the equitable quotient on these q+1 groups is K_{q+1},
giving adjacency eigenvalues q once and -1 with multiplicity q.

On the subspace of vectors whose sum in every group is zero, E acts as -I
and J acts as zero. The verified identity A^2+E=(q-1)I+J therefore gives
A^2=qI there. This subspace has dimension (q+1)(q-2). Since the trace of A
is zero and the quotient eigenvalues already sum to zero, the two remaining
eigenvalues have equal multiplicities. The complete spectrum is

    q                         multiplicity 1,
    -1                        multiplicity q,
    +sqrt(q), -sqrt(q)         multiplicity (q+1)(q-2)/2 each.

Equivalently the characteristic polynomial is

    (X-q)(X+1)^q (X^2-q)^((q+1)(q-2)/2).

This is an explicit integral spectral realization, not just a formal
moment sequence. In terms of a lower baseline d=q-k, its slack is
(2k+1)d+k^2-2, its excess is identically k, and S/d tends to 1. Thus the
same limiting root-range slack coefficient allows a single degree class,
zero variance, and a highly disconnected defect graph.

## 2. A global arithmetic obstruction if the defect is a union of cliques

Suppose G is t-regular, C4-free, and

    N=t^2-s+1,       s a fixed positive integer.

Then E is regular of degree t-s. Assume in addition that every connected
component of E is a clique. Every such clique must have the same size

    l=t-s+1.

Hence l divides N. Put a=s-1, so l=t-a and N=t^2-a. Reducing modulo l gives

    l divides a(a-1)=(s-1)(s-2).                         (1)

For fixed s>=3 this implies

    t <= (s-1)^2.                                      (2)

Indeed, l is a positive divisor of a(a-1), so t=l+a<=a^2. Thus the regular
case N=t^2-k^2+1, k>=2, cannot have a clique-union defect graph once

    t>(k^2-1)^2.

This uses the exact global component sizes. It does not exclude connected
defect graphs, line graphs, or arbitrary regular defect graphs. Assuming
the clique-union property without proving it would lose the root problem.

## 3. The remaining formal offset s=1 is also impossible for clique defects

The divisibility condition alone permits s=1. Here N=t^2, and E is assumed
to be a union of t cliques of size t. Assume t>=2.

Because A commutes with E, A preserves the space of vectors constant on
each clique. The clique partition is therefore equitable; its quotient
matrix B is a symmetric nonnegative integer t-by-t matrix, with row sums t.
On that space the identity A^2+E=(t-1)I+J becomes

    B^2=t J_t.

The diagonal entry says that each row of B has sum of squares t, while
its row sum is also t. Thus all entries are zero or one; a row of length t
and sum t is all ones. In particular B_ii=1 for every clique.

Each vertex of G consequently has exactly one neighbor inside its E-clique.
These edges form a perfect matching on each clique, so t must be even.
On the other hand, these are exactly the G-neighbors with zero codegree.
Every other incident edge lies in a unique triangle. At a fixed vertex,
the incident edges lying in triangles come in pairs, so t-1 must be even.
This forces t odd, a contradiction.

Therefore, among fixed positive offsets s and unbounded degree t, a
clique-union defect can occur only for s=2. Section 1 realizes that case at
infinitely many even prime-power degrees. This is a complete obstruction
for this particular defect structure, not a classification of all graphs
at constant offset from t^2.
