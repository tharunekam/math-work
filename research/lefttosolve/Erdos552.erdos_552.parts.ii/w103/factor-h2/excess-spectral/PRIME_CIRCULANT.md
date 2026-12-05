# Prime-order circulant square rigidity

Let p be odd and prime. Let A be a p by p integer matrix whose rows have a common sum k modulo p, with p not dividing k. Suppose its trace is divisible by p.

**Theorem.** If A² is circulant modulo p, then A is circulant modulo p. If A² is circulant over the integers, then A is circulant over the integers.

Let S be the permutation matrix of the cyclic shift on the p labels, and work over the field F_p. A circulant matrix B=A² can be written as a sum of scalar multiples of the powers of S. These summands commute. Since S^p=I and the row sum of B is k², the binomial theorem in characteristic p gives

    A^(2p) = B^p = k²I.

Every eigenvalue of A over an algebraic closure is therefore +k or −k. Indeed its pth power is a root of X²−k², and k and −k belong to F_p. Equivalently X^(2p)−k²=(X−k)^p(X+k)^p. Let m count the +k eigenvalues with algebraic multiplicity. The constant nonzero vector is an eigenvector with eigenvalue k, so 1≤m≤p. The trace is (2m−p)k=0 in F_p. Since both 2 and k are units, m=p. Cayley–Hamilton now gives (A−kI)^p=0, hence A^p=kI. In particular

    A = k^(-1) (A²)^((p+1)/2)   in F_p.

The right side is circulant. This proves the modular statement, including when A is nonsymmetric or nondiagonalizable.

For the integral statement set C=AS−SA. The exact commutation A²S=SA² gives AC=−CA. For every integral X with AX=−XA, raising the identity to the pth action gives A^p X=−X A^p. Reducing modulo p, the preceding computation yields 2kX=0, so every entry of X is divisible by p. Its integral quotient by p still anticommutes with A. Induction therefore gives p^r divisibility for every r, forcing X=0. Apply this to C. In the binary adjacency case, the modular statement already gives equality because unequal bits have different residues.

## Consequence for the actual zero-codegree leave

Let G be a simple k-regular four-cycle-free graph on p vertices with k>2. Label the vertices cyclically. If its zero-codegree leave L were circulant, the identity A²=(k−1)I+J−L would make A² circulant. Here 0<k<p and the diagonal of A is zero, so A itself would be circulant. Choose two allowed increments a,b from distinct pairs {s,−s}. Such pairs exist because the at least three allowed nonzero increments are closed under negation. The four distinct vertices 0,a,a+b,b form a four-cycle, a contradiction.

Thus no cyclic labeling makes the leave circulant, for any leave degree or step mask. In particular this rules out all the previously surviving circulant masks at orders 101 and 103 when k=8. Prior W103 notes used the stabilizer of the step mask, with a separate complete kernel check only for the radius-22 power at 101. Graphs of degree eight at both prime orders already exist, so this excludes a possible structure of their leaves. It gives no unrestricted missing order in the Erdős 552(ii) band.

The permutation matrix of a single transposition at odd prime order has circulant square I and noncirculant entries. Its trace is nonzero modulo p. At order four, the matching with pairs {0,1} and {2,3} also has circulant square I with trace zero and common row sum one. These examples illustrate the role of the hypotheses.

For prime order, a vertex-transitive leave would be circulant. Its automorphism group has order divisible by p by orbit–stabilizer. Cauchy's theorem supplies an element of order p. As a nonidentity permutation on precisely p points, this element is a single p-cycle, providing the forbidden cyclic labeling.
