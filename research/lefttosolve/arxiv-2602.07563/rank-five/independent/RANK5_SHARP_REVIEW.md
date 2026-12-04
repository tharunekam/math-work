# Independent audit of the rank-five extremal disk

For the recurrence numerator in the variable \(u=5z/(mn)\), the common open zero-free disk over all real \(m,n\ge5\) has the sharp radius given by the real zero of the square-board numerator in \((1.0429,1.043)\). Off the \(5\times5\) board the disk is zero-free up to and including its boundary. On that board the positive endpoint is the unique boundary zero, with multiplicity one.

## Square, orientation, and denominators

The reviewed coefficient table uses positive factor \(5^{10}/(mn)^5\). In the original recurrence the five auxiliary denominators \(h_i=n-5+i\) are all positive and are removed by exact division. The fifteen denominator factors on the square, in normalized coordinates, have possible zeros precisely \(1,16/15,6/5,8/5,9/5\), disjoint from the isolating interval. Thus the endpoint is an actual zero of the rational function, even after cancellation.

The normalized Cayley polynomial is \(A(s)=(s+1)^{10}V(r(s-1)/(s+1))\). For \(u\ne r\), its inverse satisfies \(\Re s=(r^2-|u|^2)/|r-u|^2\). At the square endpoint its leading coefficient \(a_0\) vanishes, while \(a_1=\Delta_1>0\), so the degree is exactly nine. For the order-\(j\) Hurwitz matrix \(H_{ik}=a_{1+2k-i}\) with zero-based indices, the first column is \((a_1,0,0,\ldots)\). The complementary minor has entries \(a_{2+2k-i}\), the ordinary Hurwitz matrix of the coefficient list \(a_1,\dots,a_{10}\). Thus \(\Delta_j=a_1\delta_{j-1}\), including order ten. Strict positivity through \(\delta_9\) excludes all remaining closed-disk zeros. Independently, a Sturm count isolates the unique real root in the interval and excludes critical points there. Direct rational Bareiss determinants at the upper endpoint give exactly one sign change in the square Routh column. This separately proves that the extremal real root is the sole square zero of modulus below \(1.043\).

## Two exact coefficient bounds

For the published endpoint calculation, let \(T=2^{10}\sum|c_{abk}|2^k\). Throughout \([0,2]\), each transformed matrix entry has bivariate coefficient \(\ell^1\) norm at most \(T\) and its derivative has norm at most \(10T\). Cofactor expansion and submultiplicativity give order-\(j\) derivative bound \(j!j10T^j\). The common \(L=100\,10!T^{10}\) controls every monomial. The primitive integer Cayley entries at \(l=A/D\) have scale \(D^{10}/g\), and a determinant has its \(j\)-th power. The degree-zero row denotes the leading Cayley entry, hence uses exponent one. The source selects the nonconstant minimum only in this row. Since \(L(h-l)\le1/16\), each reported canonical minimum greater than one stays positive. The missing constant vanishes exactly by its square polynomial. The complete ranges in both parameter exponents are \(0\) through \(10\max(1,j)\). This gives 39,731 positions and 39,730 strict inequalities at the sharp endpoint. The positive linear monomial in either parameter establishes strict leading positivity even on the coordinate axes away from the square.

The original balanced decoding is valid because multiplying input polynomials cannot produce a coordinate exponent above 100. Substitution \(M=B,N=B^{101}\) is therefore injective on support. Its width makes every signed coefficient smaller than \(B/2\) in magnitude. The carry in two’s-complement extraction recovers the unique balanced digits and the code checks all positions beyond the relevant minor’s rectangle.

The companion checker uses different arithmetic for the sharp endpoint. Around \(r=1\) it bounds the actual Taylor coefficients over \([1,21/20]\). For each pair of parameter exponents choose an integer \(H_{ab}\) bounding the absolute value of every Cayley entry coefficient and one tenth of its derivative. Then
\[
 |[M^aN^b]\,\Delta'_j(r)|\le j!\,j\,10\,[M^aN^b]H^j.
\]
At a dyadic \(q=A/D\) with \(q\le l<h<q+1/D\), it forms the entire Hurwitz matrix and uses ordinary fraction-free Bareiss elimination. All successive diagonal pivots are the leading determinants; each intermediate division is checked. It subtracts the coefficientwise derivative envelopes from \(D\) times each determinant, after clearing the common \(D^{10j}\). No gcd normalization enters this calculation. Instead of propagating balanced carries, it adds one bias word of value \(B/2\) at every coefficient location, then inspects ordinary unsigned digits. Strict absolute coefficient bounds prevent carry across locations. The complete robust sign table and root counts are in the companion receipt.

Run from the workspace root with Python, SymPy, C++17 and GMP.

~~~sh
g++ -O2 -std=c++17 resume-0615/wastlund-spectral/review_rank5_minors.cpp -lgmpxx -lgmp -o rank5-review
python resume-0615/wastlund-spectral/review_rank5_sharp.py ./rank5-review 144
~~~

This audits the sharp rank-five recurrence result. The all-rank conjecture and physical-law formalization have separate hypotheses and verification records.
