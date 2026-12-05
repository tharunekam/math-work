# Classification of consecutive runs of one-bits in every even dimension

Let n=2m≥6, 1≤t<n, and d=2ᵗ−1. For every 3≤t≤n−2 a direction-one differential fibre of x↦xᵈ on GF(2ⁿ) contains at least six inputs. The only four-uniform permutation in this full family, up to Frobenius rotations and inversion, is the inverse at t=n−1. This is an ordinary proof in all dimensions, with no asymptotic or computational hypothesis.

Blondeau, Canteaut and Charpin (2011, Corollary 4 and conclusion) reduce this classification to their even-degree APN question, which Göloğlu resolved in 2012. The present argument supplies a direct half-field determinant proof and a path to kernel verification. [Blondeau–Canteaut–Charpin](https://users.ics.aalto.fi/~blondeau/PDF/i3e-BloCanCha.pdf) · [Göloğlu](https://doi.org/10.1109/TIT.2012.2208447)

## Using every tag in the half-field

Put q=2ᵐ and L_t(Z)=Σ_{j=0}^{t−1} Z^(2ʲ). For x≠0,1 and z=x²+x, algebra in characteristic two gives

    z [(x+1)ᵈ+xᵈ] = x^(2ᵗ)+x = L_t(z).

Indeed the left equality follows by multiplying by x(x+1), and the telescoping sum proves the second equality. Every z∈GF(q) lifts to two distinct x,x+1 in GF(q²), by the quadratic equation over GF(q). In particular every nonzero tag can be used. If two distinct nonzero tags u,v have the same slope L_t(u)/u=L_t(v)/v, their sum is a third distinct nonzero tag with that slope by additivity. The three tags lift to six different inputs. It suffices to show the slopes on GF(q)* cannot be injective.

## An elementary form of the additive oval criterion

Let L(X)=Σ_{i=0}^{m−1} a_i X^(2ⁱ) on GF(q), with m≥2. If L(x)/x is injective on GF(q)*, at most one of a_1,…,a_(m−1) is nonzero. This criterion also follows from the classical classification of additive o-polynomials. Here is a determinant proof.

The q−1 distinct slopes have a unique omitted field value b. Set H=L+bX. Its slopes are exactly GF(q)*. Write c_i for its coefficients, and form the m-by-m matrix A with entries c_((j−i) mod m)^(2ⁱ), using row and column indices 0,…,m−1. Let

    F(Y)=det(A+diag(Y,Y²,…,Y^(2^(m−1)))).

The product of all diagonal indeterminates is the unique term of degree q−1 and has coefficient one. For each nonzero slope y there exists x≠0 with H(x)=yx. Raising to each successive binary power shows that the matrix evaluated at y annihilates the nonzero vector (x,x²,…,x^(2^(m−1))). Thus F(Y) is the monic polynomial of degree q−1 vanishing at every nonzero field element and equals Y^(q−1)+1.

For a subset S of indices the coefficient of Y^(Σ_{i∈S}2ⁱ) equals the principal minor of A on the complementary indices. This follows by multilinearity of the determinant and uniqueness of binary expansion. Consequently det(A)=1 and every proper nonempty principal minor of A vanishes.

Form the directed graph whose edges i→j are the nonzero entries of A. A shortest directed cycle of length less than m would induce just its cyclic edges: an extra directed edge inside its vertices either is a loop or closes a strictly shorter cycle by following the original cycle back to its start. The principal determinant on these vertices is then the signed product of its cycle edges, which is nonzero. Hence no such shorter cycle exists. Since det(A)≠0, the determinant expansion contains a nonzero permutation term. The cycles in that permutation must therefore form a single cycle through all m vertices. Any edge in addition to this cycle would again close a shorter cycle. In particular the first row has precisely one nonzero entry. Since the shift affects only a_0, the claimed criterion follows.

## The coefficients of the trace sum

Reduce the indices of the Frobenius powers in L_t modulo m when evaluating at elements of GF(q). For 1≤t≤m the nonzero coefficients have indices 0,…,t−1. For m<t<2m they have indices t−m,…,m−1, by cancellation of the repeated initial terms. In either range and for 3≤t≤2m−2 there are at least two nonzero coefficients with positive indices. By the determinant criterion some two nonzero tags have equal slopes, proving the six-input assertion.

At t=1 the function is the identity, whose direction-one derivative is constant. At t=2 the exponent 3 is not a unit because n is even. At t=n−1 the exponent is congruent to −2^(n−1) modulo 2ⁿ−1 and gives the inverse followed by an output Frobenius. The inverse has uniformity four in even dimension: the value one has the two endpoint inputs and the two primitive third roots of unity, while every other nonzero value has at most two inputs. A cyclic shift of the binary word is a Frobenius rotation, and inverse permutations preserve differential uniformity by interchanging graph coordinates. This proves the classification for each exponent or inverse whose word has a single cyclic run of one-bits.

The accompanying replay checks all 272 pairs (n,t) with 6≤n≤36 even and 3≤t≤n−2. It reconstructs six actual inputs in a quadratic extension and evaluates both original powers on every pair. This finite replay is independent of the all-dimension argument.
