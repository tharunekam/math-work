# Unrestricted quartic rigidity at orthogonal real and complex cubic blocks

Let a full-support real symmetric cubic on a Euclidean space be an orthogonal sum of nonzero multiples of \(s^3\) on lines and of \(\operatorname{Re}(z^3)\) on complex coordinate planes. Then its intrinsic quartic obstruction has zero kernel on **all** real first jets. Accordingly, any smooth symmetric-cubic field satisfying the quartic equation on a connected open set is constant if it takes one such value. No constraint on the form of the field at surrounding points is required.

This gives a nonempty real Zariski-open injectivity locus inside the space of real parts of holomorphic cubics in every complex dimension. The jet on which injectivity holds is unrestricted, including variations of the complex structure. Arbitrary nonzero complex coefficients of the pure holomorphic cubes are allowed because their phases are absorbed by orthogonal rotations of the individual planes.

## Integer matrices on at most four blocks

Identify vectors and covectors with the Euclidean inner product. Write \(J_v(u,w)\) for a real first jet, linear in its direction \(v\) and with three symmetric cubic slots. The equation at a value \(C\) is
\[
 2C(x,J_x(x,x))+5J_{C(x,x)}(x,x)-4J_x(x,C(x,x))=0
 \quad\text{for every }x .
\]
For a line the primitive product is \(C(a,b)=ab\). For a plane it is \(C(a,b)=\overline{ab}\), giving in two real coordinates the vector \((a_1b_1-a_2b_2,-a_1b_2-a_2b_1)\). Products between different blocks vanish.

The four coordinates of a jet coefficient determine a set of at most four distinct blocks. In each coordinate monomial of the obstruction, take the union of the input blocks and the output block. For each contribution of a fixed jet coefficient, this union is precisely its original block set. In the first summand the outer product uses the output block of the jet and an input in that same block. In the second and third summands the quadratic argument replaces one block coordinate by two coordinates from the same block. Therefore different block sets contribute to disjoint coefficient spaces.

It remains to examine the jet coefficients using every block in a chosen set of size one to four. The order of the blocks is immaterial. The following table records integer square minors on the complete column sets. An R denotes a real line and a C denotes a complex plane.

| Blocks | Columns | Determinant modulo 1009 |
|---|---:|---:|
| R | 1 | 866 |
| C | 8 | 249 |
| RR | 6 | 204 |
| RC | 21 | 386 |
| CC | 64 | 353 |
| RRR | 9 | 563 |
| RRC | 22 | 275 |
| RCC | 52 | 804 |
| CCC | 120 | 712 |
| RRRR | 4 | 140 |
| RRRC | 8 | 397 |
| RRCC | 16 | 461 |
| RCCC | 32 | 402 |
| CCCC | 64 | 377 |

The [verifier](verify-mixed-cubic-blocks.mjs) enumerates each direction index and sorted triple of cubic indices. It symmetrizes each cubic basis element by its distinct permutations, evaluates the displayed obstruction at integral test vectors, records independent scalar rows, and computes the determinant of the resulting square matrix a second time by elimination with row swaps. The [certificate](mixed-cubic-block-minors.json) records every selected sample index and output coordinate and the seed for reproducing the integer inputs. Each nonzero residue proves injectivity over the reals. The positive-dimensional cases use every column, including non-holomorphic and non-tangent variations.

## Weights and connected fields

Give the individual blocks signed nonzero weights \(\lambda_i\), and let \(D\) multiply the \(i\)-th block by \(\lambda_i\). In lowered four-linear notation define \(J'(a,b,c,d)=J(D^{-1}a,D^{-1}b,D^{-1}c,D^{-1}d)\). If \(C_0\) is the primitive sum and \(C_\lambda\) the weighted sum, then
\[
 F_\lambda(D^{-1}y)=D^{-1}F_0(y),\qquad
 {\cal O}_{C_\lambda}(J)(D^{-1}y)=D\,{\cal O}_{C_0}(J')(y).
\]
The first identity holds separately on each block. For the second one, lowering all four jet slots gives \(J_{D^{-1}a}(D^{-1}b,D^{-1}c)=D J'_a(b,c)\). The outer block product satisfies \(C_\lambda(D^{-1}y,Du)=D C_0(y,u)\). These identities apply directly to the three quartic summands. Since \(D\) is invertible, the weighted conclusion follows.

Full column rank of the intrinsic matrix persists in an open neighborhood of such a value and is the nonvanishing of polynomial minors in the cubic coefficients. Near any point of the fiber over the given value the entire field derivative therefore vanishes. The fiber is open and closed, hence is the whole connected domain. The polynomial-minor condition remains nonempty upon restriction to real parts of holomorphic cubics because the pure complex-plane sum is one instance.

The general deduction uses exact finite linear algebra and the block-set argument above. A Lean certification of these particular fourteen minors is pending.
