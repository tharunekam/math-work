# Exponential peak loss in growing coordinate degree

Allow the field degree e of the moment construction to change from stage to stage. With the standard carry-free base b=hp, the positive critical peak requirement itself forces an infinite subsequence of **bounded** field degrees. Thus the B₃ upper exponent 2/11 remains sharp even when the degree is freely varied between stages. This conclusion uses the critical peak hypothesis; it does not claim a uniform finite-degree jet estimate when e varies.

Let h≥2, p>h prime and q=p^e. The high coordinate graph (a,…,a^{h−1}) in the prime-field space F_p^{(h−1)e} is B_{h−1} under equal-length comparison by Newton's identities. Any invertible affine transformation preserves this property. Write its coordinates using their ordinary representatives as the high integer H in base b, with λp≤b≤Cp for constants λ>1,C independent of e,p. Let the physical sites be D+L H+z, 0≤z<L and L≥c q with c>0 independent of e,p. Parameter subsets and arbitrary low payloads are allowed.

## Packing a partially filled digit

In an interval of high-label length Y≥1 choose t=floor(log_b Y). If t is at most the high digit count minus one, split the interval at a multiple of b^{t+1}; at most two nonempty pieces result (a harmless single integer endpoint is allowed). On each piece all digits above position t are fixed, and its digit t ranges over at most 2+Y/b^t consecutive integer values. In an (h−1)-term sum in the **prime-field vector group**, the bottom t digits can take at most p^t values, all digits above t are fixed, and digit t has at most O_h(1+Y/b^t) possible residues. The latter bound follows by taking the ordinary sum of the consecutive representatives before reducing modulo p. Since the graph is B_{h−1}, the integer number N of sites in the piece satisfies binomial(N+h−2,h−1)≤O_h(p^t(1+Y/b^t)). Thus

    N ≤ C_h [ Y (p/b)^t ]^{1/(h−1)}.

Summing over at most two pieces costs only a fixed factor. If t exceeds the available digit count, use the total cap N≤q. The same argument without digit restrictions, or the B_{h−1} bound for high integer sums when b≥(h−1)(p−1)+1, gives N≪_h Y^{1/(h−1)}. Even without this last carry condition the displayed inequality itself gives that bound on intervals within the digit envelope; larger intervals are already covered by the total cap.

For physical initial heights X in a stage, high labels lie in an interval of length at most X/L+2, regardless of the translation. Take Y=max(1,X/L+2). For X≥R with R→∞ the rounding contribution O_h(1)/X^{1/h} vanishes uniformly. If X/L≤q^{1/2}, the unsaved bound gives normalized contribution O_h,c(q^{−1/(2h)}) plus this rounding term (the exponent follows by substituting Y≤O(q^{1/2}) in Y^{1/[h(h−1)]}/q^{1/h}). If X/L≥q^{1/2}, then t≥c_C e−1 since b≤Cp and p>h. In this range the digit estimate gives N≪η Y^{1/(h−1)} with η=exp(−c_{h,λ,C}e), and also N≤q. Combining the two bounds,

    N ≤ C min(q, η Y^{1/(h−1)}) ≤ C η^{(h−1)/h} (qY)^{1/h}.

Here qY is comparable up to a one-sided constant to X because L≥cq and X/L is large. If Y exceeds the full b^{(h−1)e} envelope, then directly q/(L Y)^{1/h}≪(p/b)^{(h−1)e/h}. Consequently the fresh critical contribution at every height is bounded by O(exp(−c′e)+q^{−1/(2h)})+o_R(1), uniformly in the digit orientation. Constants depend on the fixed h and radix ratios.

## Varying the field degree

At stage n suppose the old endpoint R_n≤C₀ q_n tends to infinity; assume the next endpoint satisfies R_{n+1}≥c₀ q_n^h with c₀>0 independent of the stage, as automatically follows from retaining a uniformly positive fraction of the q_n field parameters in a true B_h row. Later stages lie strictly above the preceding endpoint. Universal h-term counting gives A(R_n)≪_h R_n^{1/h}. If e_n→∞, the new normalized contribution is uniformly o(1) across the whole stage. At its final endpoint the old contribution also vanishes, since R_n/R_{n+1}→0. Hence A(R_{n+1})/R_{n+1}^{1/h}→0. Between consecutive endpoints the old normalized contribution cannot exceed its value at the first endpoint, and the new contribution tends to zero uniformly. Thus the global upper critical limit is zero.

Contrapositively an infinite row with positive critical upper limit has infinitely many stages with e bounded, and hence a subsequence with one fixed e and p→∞. For h=3 apply [MomentJetSubspaceBarrier.md](MomentJetSubspaceBarrier.md) to that subsequence at its height X=floor(p^{11e/6}); the counting estimate needs only an upper bound R_n=O(p^e), a lower bound L≳p^e, and later stages above X. It follows that the lower logarithmic exponent is at most 2/11 for this full variable-degree architecture with positive peak. Degree two supplies equality. More particularly, if all degrees are odd, [AllDegreesCubicMomentClassification.md](AllDegreesCubicMomentClassification.md) gives the sharp upper 5/29, attained by fixed degree fifteen.

