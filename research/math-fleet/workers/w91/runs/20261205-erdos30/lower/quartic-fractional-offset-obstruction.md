# Fractional offsets on the Bose quartic

Let k be algebraically closed of characteristic p, and let K=k(C) be the function field of the geometric normalization of

    C: x³y+x²y²+xy³−xy−x−y=0.

Write Z=x³y² and Z'=y³x². At a finite-field point with y=x^q, these are the two conjugates of the site x^(2q+3). The affine line through 1 and Z is tested by the determinant

    (H−1)(Z'−1)−(H'−1)(Z−1),

where H,H' represent a candidate intervening site and its conjugate. The result below concerns identities on a curve. It allows individual finite-field points to have additional collinear sites.

## Fixed rational slopes and offsets

Fix integers a,b and d≥2 with gcd(a,b,d)=1. Assume either p∤d or p|b. The latter is necessary for (aq+b)/d to be integral at any q of characteristic p dividing d. In an algebraic closure of K choose any two roots

    H^d = x^b y^a,       (H')^d = x^a y^b.

The displayed determinant is nonzero. In particular, no site with fixed genuinely fractional exponent j=(a q+b)/d gives a generic secant identity for the distance 2q+3 on this quartic. This applies on the finite-field orders where j is an integer and an interior site. The theorem includes both j=b₀q+c₀+s(q+1)/d and j=b₀q+c₀+s(q−1)/d after reducing the fixed fraction, including every half-offset available in odd characteristic.

### The coordinate lattice

For every reduced triple with p∤d, x^b y^a has no dth root in K. At the smooth points P=[1:0:0] and Q=[0:1:0] the valuation pairs of (x,y) are (−1,2) and (2,−1). For instance, in coordinates [1:Y:U] the equation at P is

    Y+Y²+Y³−YU²−(1+Y)U³=0.

The derivative in Y is 1. Thus U is a uniformizer and Y starts at order three. A dth root in K would require d to divide both −b+2a and 2b−a, hence both 3a and 3b. Because the triple is reduced, d divides 3. The only remaining case is d=3, in characteristic different from 3, with a+b=0 modulo 3 and b nonzero modulo 3. The monomial then differs from (x/y)^b by a cube.

For completeness set r=x/y and u=1/y. The equation

    (r+1)u³+r u²−r(r²+r+1)=0

is Eisenstein at r=0, so [K:k(r)]=3. If r were a cube, then K=k(r^(1/3)), a cubic Kummer extension unramified at every finite nonzero value of r. At r=ω, u=0, for a primitive cube root ω, the r-derivative is −ω(2ω+1)≠0. The u² coefficient is ω, so u is a uniformizer and r−ω has valuation exactly 2. This ramification contradicts the Kummer description. Consequently r, and also r^b for b nonzero modulo 3, are noncubes. This argument also covers characteristic two. The same proof with a and b interchanged excludes a dth root of x^a y^b.

### Conjugate traces

First suppose p∤d. Let L=K(H,H'). All dth roots of unity lie in k and d is invertible. Thus L/K is a finite Galois extension with group inside μ_d × μ_d. Every conjugate of H is a constant root-of-unity multiple of H. Since H is outside K, its corresponding group character is nontrivial and Tr(L/K)(H)=0. The same holds for H'. Collinearity would imply

    (Z'−1)H − (Z−1)H' = Z'−Z.

Applying the field trace gives 0=[L:K](Z'−Z). The degree divides d², and Z'−Z=x²y²(y−x) is a nonzero function. This contradiction proves the assertion. It applies to every choice of the roots, including the choices induced by finite-field exponents.

The simpler norm case uses only one valuation. If d divides q+1, U=x^((q+1)/d) satisfies U^d=xy, while U'=ζU for some dth root of unity. Collinearity for an offset s(q+1)/d would put U^s in K. At P the valuation of xy is 1, and 0<s<d precludes a rational dth root of (xy)^s.

### Denominators divisible by the characteristic

Write d=Dm where D=p^e and p∤m. If m>1, raise the secant relation to D. Its coefficients are in K, with endpoints Z^D and (Z')^D, and the two site parameters H^D and (H')^D are mth roots of x^b y^a and x^a y^b. The triple (a,b,m) is reduced. The same trace argument therefore gives a contradiction because (Z')^D−Z^D is nonzero.

It remains to consider d a pure power of p. Integrality at a q of characteristic p implies p|b, hence p∤a. Upon raising the putative collinearity relation to d, it becomes

    ((Z')^d−1) x^b y^a − (Z^d−1) x^a y^b = (Z')^d−Z^d.

Differentiate in the local uniformizer U at P. Every dth power and each power x^b or y^b has zero derivative. Cancel the common nonzero scalar a to obtain

    ((Z')^d−1) x^b y^(a−1) dy/dU = (Z^d−1) x^(a−1) y^b dx/dU.

Both endpoint factors are units at P, since v(Z)=1 and v(Z')=4. Also x=U⁻¹, v(y)=2 and v(dx/dU)=−2. Put κ=v(dy/dU). Equating valuations yields 3(a−b)=1−κ. At odd characteristic y=U²+O(U³), so κ=1. The resulting equality a=b contradicts p|b and p∤a.

In characteristic two the local equation with derivative 1 in Y gives

    Y=U³+U⁵+U⁷+U⁸+O(U⁹).

Indeed substitution cancels every coefficient through degree eight, and the simple-root condition fixes the truncation uniquely. Dividing by U gives y=U²+U⁴+U⁶+U⁷+O(U⁸), so κ=6. The necessary valuation equality would read 3(a−b)=−5, which cannot hold for integers. This finishes every characteristic relevant to an integral site.

## Scope

For a fixed characteristic and fixed triple the zeros of the nonzero determinant are a finite set on each relevant normalized cover. A fixed finite list of these rational offsets therefore cannot impose this next secant generically. This excludes every fixed genuinely fractional rational affine exponent which defines an integer site. Offsets depending arbitrarily on the generator, other curves, and arguments involving many sites without any individual generic collinearity remain outside its scope. The finite-field rows at q=11 and q=13 do have longer empty arcs. The all-N two-sided Erdős 30 estimate remains open.

The underlying quartic and the valuations used above are also derived in `bose-primitive-quartic.md`. This is an ordinary mathematical proof.
