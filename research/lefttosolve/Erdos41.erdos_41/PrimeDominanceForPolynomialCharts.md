# Prime-dominance and the failure of nested residue-ring polynomial charts at critical density

Fix h≥2 and a number d of coordinates. For each integer Q≥2 take arbitrary integer polynomials f₁,…,f_d, with no bound on degree or coefficients, and arbitrary integer weights w₁,…,w_d. Map t modulo Q to the ordinary integer
```
a(t)=Σⱼ wⱼ [fⱼ(t)]_Q,
```
where [ ] denotes the least nonnegative residue. Choose any n distinct sites from this chart forming an ordinary B_h row. For every c>0, the inequality n≥cQ forces **Q=p b with p prime and b bounded solely in terms of c,d,h**. The same conclusion holds when the chosen coordinate vectors themselves are B_h modulo Q in the product group. This does not assume that the polynomials or weights agree across moduli.

In particular along any infinite strictly increasing divisibility chain Q₁|Q₂|… one has nᵢ/Qᵢ→0 for every such choice of fixed h,d and possibly stage-dependent charts. Indeed if infinitely many moduli were good with nᵢ≥cQᵢ, their dominant primes would be unbounded. Once a dominant prime p exceeds the uniform cofactor bound, p divides every later good modulus and must be its dominant prime too. All those later moduli are then bounded, a contradiction. This excludes a direct nested *residue-ring polynomial* construction at critical scale even along subsequences of arbitrary sparsity. Finite fields of order pᵏ and the ring of integers modulo pᵏ are different objects; the statement concerns the latter.

## Carry coloring for two coprime factors

Choose one parameter for each actual selected integer site. Suppose Q=uv with gcd(u,v)=1 and u,v≥2. Associate each parameter with the edge (t mod u,t mod v) in the bipartite CRT graph on u and v vertices. For each coordinate the exact least residue can be written
```
[fⱼ(t)]_Q = v Aⱼ(t mod u)+u Bⱼ(t mod v)−Q εⱼ(t),
```
with Aⱼ=[v⁻¹fⱼ]_u, Bⱼ=[u⁻¹fⱼ]_v and εⱼ either 0 or 1. The two positive summands have total below 2Q. Color each actual edge by the vector of d carries and take a largest color class, with at least n/2^d edges. In that class the weighted integer labels are the sum of a term belonging to the left endpoint, another belonging to the right endpoint, and a common constant. Any simple cycle of length 2j≤2h therefore gives two equal sums of j different labels by alternation. Pad to h with copies of any selected site. The two multisets of distinct actual sites differ, contrary to B_h. The graph has girth greater than 2h. In the purely modular version every cycle already gives a modular equality, without coloring.

In particular the graph is C₄-free. If e is its size and the right degrees are dᵧ, then Σ dᵧ(dᵧ−1)≤u(u−1), since two distinct left vertices have at most one common right neighbor. Cauchy gives e²/v−e≤u², thus e≤v+u√v. Relabeling the two parts so u≤v and using α=c/2^d≤e/(uv), we obtain α≤1/u+1/√v≤2/√u. Thus in *every* coprime factorization of a good Q its smaller factor is at most K=ceil((2/α)²).

If Q>K³, at least one of its maximal prime-power factors exceeds K: otherwise multiply these pairwise coprime blocks until their product first exceeds K; that product is ≤K² and its complement exceeds K. For any maximal prime power P>K the complement W=Q/P must now satisfy W≤K.

## Local jets at repeated prime factors

Write P=pᵏ for any maximal prime-power factor of Q, with complement W. Choose an integer 1≤e≤k. Group the parameters by t mod W and t mod pᵉ. For a given class write t=t₀+pᵉx modulo pᵏ. Expanding the polynomials at t₀ gives integral Taylor coefficients, including when p divides one of the usual factorials: use the binomial expansion of each monomial. In an h-sum of parameters in that class all vector sums modulo pᵏ are determined by the scalar sums
```
Σᵢ xᵢʲ mod p^(k−je),     for positive j with je<k .
```
The vector sum modulo W is fixed. Hence the number of possible coordinate-sum vectors modulo Q is at most p^Σⱼ(k−je)₊. Each modular vector lifts to at most h^d actual coordinate-sum vectors since each coordinate is an h-sum in [0,h(Q−1)]. The scalar weighted sum has at most that many possibilities as well. If the class contains b chosen vertices, binom(b+h−1,h) is a lower bound on the number of such sums. Summing the resulting uniform class cap over the W pᵉ parameter classes yields
```
n ≤ C W p^[e+(1/h)Σ_{j≥1}(k−je)₊],       C=(h!h^d)^(1/h).
```
For a modular B_h chart one can replace h^d by one. In particular e=ceil(k/2) gives
```
n/Q ≤ C p^{−(1−1/h)floor(k/2)}.
```
Thus n≥cQ implies p^floor(k/2)≤U=(C/c)^(h/(h−1)). If k≥2 then pᵏ≤U³ because k≤3floor(k/2). A good Q greater than max(K³,KU³) can consequently have only a first-power dominant prime. This proves the asserted prime-dominance criterion, with every smaller Q absorbed into the cofactor constant.

## Optimized prime-power exponent

For Q=pᵏ alone, optimizing the jet bound over e gives
```
n ≤ C p Q^γₕ,    γₕ = min_{r≥1} [1/r+(r−1)/(2h)].
```
Choose e=ceil(k/r) for a minimizing r. For all k≥1 this e lies in [1,k]. Increasing e from k/r to its ceiling costs less than one in the exponent, whereas the positive-part sum can only decrease. The minimizer satisfies r(r−1)/2≤h≤r(r+1)/2. For h=3 the exponent is 2/3, and for h=4 it is 7/12. With h=3 and k even one may choose e=k/2 with no rounding penalty. This applies to arbitrary polynomial coordinate maps; the possible integer carries do not affect the exponent when d is fixed.

For reduced rational maps the same argument applies on parameter sites where all denominators are units modulo Q: CRT factorization still holds and each denominator inverse admits a finite integral geometric expansion in pᵉ on a fixed class. The ordinary B₃ hypothesis in Erdős 41 imposes no polynomial-chart assumption. The theorem excludes this particular family of nested constructions.
