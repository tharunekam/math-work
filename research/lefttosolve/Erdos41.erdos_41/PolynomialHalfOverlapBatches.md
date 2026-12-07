# Polynomial-height two-site forcing batches and robust dense B₃ rows

Every prescribed finite B₃ prefix extends to an infinite B₃ row A with two simultaneous properties:
```
A(X) ≳ X^(1/15) for all sufficiently large X,
liminf_N |X' ∩ {a₁,…,a_N}|/N > 1/2  implies  X'⊂A for every B₃ set X'.
```
The implied constant may depend on the initial prefix. The construction retains the pair forcing of [HalfOverlapGenericRigidity.md](HalfOverlapGenericRigidity.md), replacing exponential digit tags by four finite-field moments at each stage.

## Four moments identify mixed weights 2 and 3

Choose a prime p≡11 (mod 168). Then p>7 and both 21 and 6 are nonsquares in Fp, by quadratic reciprocity (their discriminants divide 168 and both have character −1 modulo 11). For t∈Fp use t,t²,t³,t⁴. Among three sites of the forms 2U_t and 3U_t, a separate residue tag recovers how many weights equal 3. For three equal weights the first three moments identify the sites by Newton's identities. For the mixed case let the equal weights be w,w and the distinguished one be u, so (w,u)=(2,3) or (3,2). We prove that the weighted moments of orders zero through four uniquely identify the two equal-weight parameters as an unordered pair and the distinguished parameter separately, including repeats.

Subtract the common weighted mean from every parameter; all moments through order four still agree by the binomial theorem. Put k=u/(2w). Write the distinguished centered site as a and the other two as −ka±x. Put s=x²+k(k+1)a², their weighted second moment divided by 2w, and T=(k+1)(2k+1). Dividing by 2w, the third and fourth moments are respectively
```
kT a³−3ks a,              s²+k(2k−1)(2s a²−T a⁴).
```
All denominators and k,2k−1,T are nonzero in the stated characteristic. For a different candidate b, third-moment equality gives T(a²+ab+b²)=3s. Fourth-moment equality gives (a²−b²)(2s−T(a²+b²))=0. If a²≠b², eliminating s yields (a−b)²=0, a contradiction. Otherwise b=−a with a≠0, third-moment equality gives 3s=Ta², and x²=(1−k²)a²/3. For k=3/4 this scalar is 7/48=21/12². For k=1/3 it is 8/27=6·(2/9)². Both are nonsquares. Thus b=a, and equality of s recovers x up to sign.

## Integer row with controlled early heights

Let Q=10p, let [t] denote the least residue, and set
```
U_t=10([t]Q³+[t²]Q²+[t³]Q+[t⁴])+1   for 0≤t<p.
```
For a sum of at most three sites of the form wU_t, w∈{2,3}, the residue modulo 10 gives the total weight ≤9. After removing that residue, none of the base-Q digit sums carries. Equal triples have the same weight composition, and the finite-field moment lemma identifies the ordinary sites with multiplicities. The same conclusion for equal numbers of one or two sites follows by padding with a common site. The U_t increase with t and satisfy U_t≤C(t+1)p³, including U_0=1; their maximum is O(p⁴).

For a prescribed finite prefix F and a missing target n, take an integer H>6max(1,max_{a∈F}|a−n|) and large enough that n+2H>max F. Append all n+2HU_t and n+3HU_t in sorted order. A triple-sum comparison, after subtracting 3n, gives equal shifted old sums by reduction modulo H. If the numbers of new sites on both sides agree, their weighted multiset is determined by the preceding argument, and then the old multisets agree. If the numbers differ, zero versus a nonzero number is impossible by positivity. One versus two or three is impossible since the total weights in their modulo-10 tags lie in disjoint ranges. Two versus three leaves one old shifted site versus none, forcing n∈F. The full union is B₃. Every B₃ set containing n keeps at most p of the 2p new sites, by 3(n+2HU_t)=2(n+3HU_t)+n.

## Infinite construction

Start with enough sites that the following estimates apply; this preliminary finite growth can use unrestricted large safe sites. Schedule every nonnegative target infinitely often with target at each stage at most the current height, e.g. enumerate triangular initial segments. If a requested target already belongs to F, use instead any missing target ≤max F, which exists once F has a fixed skipped site. Preserve an initial skipped site by a finite extension if necessary. Write N for the number of sites and V≥1 for the current height. Take H=10(V+1) and choose an admissible prime N²≤p≤2N². Existence at all sufficiently large N follows from the prime number theorem for the fixed reduced residue class 11 mod168. The new rank is N'=N+2p. The new height is at most C V p⁴. Inductively V≤C₀ N⁸, with a constant independent of stages: if the preceding normalized ratio is R=V/N⁸, then the new ratio is at most C R N⁸/p⁴ times a numerical constant, which alone would give a recurrent constant factor. To make the contraction explicit choose instead K N²≤p≤2K N² with one fixed sufficiently large K; then V'/(N')⁸≤C'R/K⁴. This yields the asserted uniform bound. The same prime progression theorem gives these intervals.

After the first j new parameters are present, their 2j sites all lie below n+3H·Cj p³. Thus for every intermediate rank k between N+1 and N', the k-th site is at most C V (k−N+1)p³, by taking the first ceil((k−N)/2) parameters. This is O(N¹⁴ k)=O(k¹⁵). Therefore A(X)≳X^(1/15). At any fixed missing target n its batches have p≥K N² parameters along arbitrarily late stages; any B₃ X' containing n has overlap at the end of these batches at most (N+p)/(N+2p), which tends to 1/2. This proves the joint assertion.
