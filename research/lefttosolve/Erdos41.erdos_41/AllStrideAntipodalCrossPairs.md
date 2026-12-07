# Exact cross-pair progression at every cubic-scale stride

Fix L≥1. For every sufficiently large prime p≡3 mod 4 and every prescribed integer stride 1≤s≤p² there is a B₃ row of n=p−1 sites in [0,C_L p³]. Its two physically separated half-blocks have a perfect matching whose M=n/2 pair sums are a single arithmetic progression of step exactly s. For every 1≤k≤Lp, the total number of ordered comparisons between unordered pair sums at positive discrepancy ks is exactly max(M−k,0). Every such comparison uses two distinct matched pairs. Distinct single sums and distinct unordered double sums of the same length are separated by at least min(s,p)/4. For single sites the stronger exclusion
```
x(t)−x(u) ≠ ks+r     (1≤k≤Lp, |r|<min(s,p)/4)
```
also holds. The cubic diameter constant is independent of s.

The prime generator and exponent notation is the same as in *AntipodalCrossPairIntervals.md*. Let U,V be the centered integer representatives in [−M,M] of t,1/t. They are odd functions under t↦−t. Set Z=floor(e(t)/2), η=e(t) mod 2. Antipodal partners have η-sum one and Z-sum j+(M−1)/2, for 0≤j<M. For odd D≥1 split an integer A as A=D A_h+A_l with |A_l|≤(D−1)/2. Both split components commute with negation. Use B=16(L+1)p throughout. All raw sites below may be jointly translated to the nonnegative integers.

**Strides s≤64p.** Let D be the largest odd integer at most 1+s/32, split V=D V_h+V_l, and put H=16(1+ceil(p/D)). Encode
```
x=V_l+s[Z+B(V_h+H(U+8pη))].
```
Here |V_l|≤s/64, |V_h|≤p/(2D)+1/2 and s/D is absolutely bounded. The diameter is O_L(s p²(1+p/D))=O_L(p³). Each coordinate from V is odd under the antipodal involution. The parity tag is in the top position and puts the η=0 sites strictly before the η=1 sites with a macroscopic separation at fixed L.

In any triple equality reduction modulo s recovers ΔV_l=0, including D=1 when that digit is identically zero. Divide by s and reduce modulo B to get ΔZ=0. The bounded high digit then gives ΔV_h=0 and Δ(U+8pη)=0. This last equality gives ΔU=Δη=0 separately. Therefore the sums of t,1/t, and e(t)=2Z+η agree between the two triples. Their field products agree, and the cubic decoder proves B₃.

For a comparison of one or two sites per side at discrepancy ks+r, where 0≤k≤Lp and |r|<min(s,p)/4, the same operations give ΔV_l=r, ΔZ=k, ΔV_h=ΔU=Δη=0. If k=0, the field parameter sums and products agree, enough to determine either a singleton or an unordered pair; hence r=0. For any singleton comparison U equality alone forces the sites equal, ruling out k≥1 in the indicated bands. If r=0, the reciprocal sums also agree. At k>0 an unordered pair of nonzero parameter sum is therefore impossible, since its sum and reciprocal sum determine its product. All comparisons at exact ks are consequently between antipodal pairs. Their Z-sums run through M consecutive values and their other summed digits are constant. This proves the exact stated count.

**Strides 64p<s≤p².** Put Q=8p, choose the largest odd D≤1+s/(32Q), and split U=D U_h+U_l. With H=16(1+ceil(p/D)) use
```
Y=V+Q U_l,       x=Y+s[Z+B(U_h+Hη)].
```
Here |Y|≤p/2+s/64<3s/128, and Q exceeds all possible triple differences of V. The diameter is O_L(s p(1+p/D))=O_L(p³). Antipodes cancel both parts of Y as well as U_h; the top η-tag again separates the two blocks. For a triple equality first recover ΔY=0 by reduction mod s, then ΔU_l=ΔV=0 by reduction mod Q. The remaining two digits recover ΔZ=0 and Δ(U_h+Hη)=0, hence ΔU_h=Δη=0. For a one- or two-site comparison at ks+r as above one obtains ΔY=r, ΔU_l=0, ΔV=r, ΔZ=k, ΔU_h=Δη=0. The same parameter and product arguments give all previous conclusions.

## A single infinite row and the fixed-stride obstruction

For any unbounded prescribed set of positive integer strides S, there is one globally maximal infinite B₃ set with positive critical counting density on a sequence of prefixes, each carrying the displayed exact pair-sum discrepancy profile at its own stride chosen from S. The newly matched sites make up 1−o(1) of the whole prefix. One can instead realize prescribed growth exponents for the strides, including every member of any countable list in [0,2] infinitely often.

Indeed, let the finite current row lie in [0,T]. Choose s∈S and p≡3 mod 4 so that min(s,p)>20(T+1), s≤p² and the current population is o(p). The finite row above may be placed in a distant interval [Kp³,(K+C_L)p³] with fixed K depending on L only: choose K large enough to separate the different numbers of new terms even after any displacement ks≤Lp³. In a comparison of h=3 equal sums with equal numbers of new terms, one or two new terms on each side must already agree, by the shorter-sum separation and the old discrepancy ≤2T. Cancellation leaves equality of the old multisets by B₃ and padding. Three new terms and zero new terms are covered by their native B₃ conditions. Thus the complete row remains B₃.

For the stated *exact* discrepancy count in the whole prefix, pair sums with zero, one or two new terms occupy separated ranges even after the tested shifts. Two old pair sums cannot differ by ks≥s. A comparison involving one new site on each side would give x(t)−x(u)=ks+r with |r|≤T, excluded above. Hence all comparisons at ks are precisely the antipodal comparisons already counted. To impose global maximality without later inserting any sites below a recorded endpoint, interleave the finite unrestricted-host anchor gadget of *SharpMaximalHostDensity.md*: any admissible missing x can permanently be blocked by three sufficiently distant fresh sites before choosing the next parameters. All old and new vertices enter counts at their actual physical locations.

For α∈(0,2] one may select s=floor(p^α) with p sufficiently large at the relevant stages; for α=0 use an unbounded subpolynomial s such as floor(log p). A diagonal schedule realizes any countable list. By contrast the fixed-stride argument of *AntipodalCrossPairIntervals.md* bounds the lengths of **all** progressions in 2A of each single fixed stride for every infinite B₃ set. Thus the distinction between bounded and diverging available strides here is exact.

Finally the triangular profile creates permanent excluded *site* differences. For 1≤k<M the equality between two disjoint matched pair sums at difference ks rules out any equality b−a=ks among sites of the current row or any future B₃ extension. Otherwise cross-addition gives two equal triple sums with unequal multisets. Consequently the entire infinite row has no site differences s,2s,…,(M−1)s at each chosen stage. This is compatible with the positive critical endpoints obtained here.

The native replay in *verify_antipodal_crosspair_profiles.mjs* checked 78 rows at prescribed strides, 6,396,800 triple sums and 9,220 full displacement counts, including both digit layouts and their boundary cases.
