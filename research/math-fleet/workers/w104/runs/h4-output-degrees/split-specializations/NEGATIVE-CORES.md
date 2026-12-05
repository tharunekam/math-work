# Negative powers and the inverse family

Write `f_s(0)=0` and `f_s(x)=x^(−s)` otherwise. The parameter `s` is the size of a negative exponent representative, not the modular inverse of a positive exponent. For odd `s≥3`, the direction-one derivative away from `x=0,1` is the separable rational function
```
R_s(X) = A(X)/B(X),
A(X)=(X+1)^s+X^s,      B(X)=X^s(X+1)^s.
```
Here `A` and `B` are coprime, since `A(0)=A(1)=1`. The induced map on the projective line has degree `M=2s` and is separable: its poles at zero and one have odd order `s`. Also `R_s(X+1)=R_s(X)`.

For a monic binary irreducible `h` of degree `e` with nonzero constant term, compute the ordinary polynomial `P_h=B^e h(A/B)`. It has degree `2se`. Suppose it is squarefree with `ν_i` irreducible factors of degree `i`. None of the roots is a pole or infinity. A selected root `b` of `h` receives exactly `(i/e)ν_i` of the input roots for each factor degree `i`. The splitting field of the generic map over `F₂(t)` has constant degree dividing `lcm{i:ν_i>0}` by simple-root Hensel lifting at `t=b`. Taking gcds of these least common multiples over several test polynomials gives `c|G`. For any chosen subset of factor degrees `I`, setting `L=lcm(I)` and adjoining the corresponding lifted roots gives a subfield whose constant degree divides `gcd(G,L)`, as in the positive-core argument. Selecting the `i` for which `gcd(G,i)|2` gives the certified partial fibre throughout sufficiently large even dimensions. If `G|2`, all `2s` roots of a rational fibre occur eventually. The underlying finite-field function also has exceptional inputs zero and one, which are unnecessary for these lower bounds.

## Effective bound for six inputs

Take representatives from three distinct input pairs `{x,x+1}` in the specialization field, and lift them. On the algebraic closure define `C` by the equation `R_s(u)=R_s(v)` in the product of two projective lines. It is a divisor of bidegree `(M,M)` finite over either coordinate. Its generic fibre is étale. Remove the diagonal and translation graphs as divisors, each with multiplicity one by generic separability. The residual divisor `C'` has bidegree `(T,T)`, where `T=2s−2`. It is finite flat over the first projective line: it is finite because it lies inside the original finite fibre product; every irreducible component dominates the line since all fibres are finite, and a Cartier divisor has no embedded associated components. Its finite module over each base DVR is therefore torsion-free. It is generically étale.

The curve `Z=C'×_{P¹}C'` in the product of three projective lines is finite flat over the first projective line and generically étale, so it is reduced. It is the proper intersection of divisors of multidegrees `(T,T,0)` and `(T,0,T)`. In the Koszul resolution, Künneth gives vanishing first cohomology for the negative of each individual divisor and vanishing second cohomology for the negative of their sum. Hence `H⁰(O_Z)=k` and `Z` is connected. The same resolution and `χ(O(a,b,c))=(a+1)(b+1)(c+1)` give
```
p_a(Z)=1+T²(2T−3).
```
Consequently the normalization genus of each geometric component is at most this value. The three lifted representatives generate a component defined over their full constant field as in the positive-degree proof. Each of the three coordinate-point divisors has total intersection degree `T²` with `Z`. Exclude the points with any coordinate 0, 1 or infinity, plus the equality and translation graphs for each of the three coordinate pairs. These divisors lose at most `9T²+12T²=21T²` geometric points on the normalization of the selected component, since the three chosen pairs are distinct and the coordinates are nonconstant. Hasse–Weil guarantees an admissible point whenever
```
2^(n/2) ≥ 2T²(2T−3)+23,
```
provided `n` is even and the selected constant field has degree dividing `n`. Indeed `2g≤2+2T²(2T−3)` and the rational point count after exclusions is at least `21(2^(n/2)−T²)+1>0`. The three resulting pairs give at least six ordinary inputs.

For `s=1` the ordinary inverse function has uniformity four in every even degree. The two exceptional inputs 0 and 1 give output one, and the other inputs for this output are precisely the two roots of `X²+X+1`. Other outputs have at most two ordinary solutions. Multiplying `s` by a power of two preserves uniformity by output Frobenius.
