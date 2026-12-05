# The Sadowski fifth group element on other split-cubic fibers

Keep the notation of SplitFamilies.md. Let the distinguished root be the reduced rational number s. Write v=(s−1)w, t=v−1, b=s²(s+1)w−2s−1 and c=1+vb. Put S=(0,1) on y²=(1+x)(1+bx)(1+cx), and let R have coordinates

$$
(s^2v-2s+1,\;s(s-1)(s^2w-2)(s^2w-1)((s^2-1)w-2)).
$$

The abscissa H of S+2R+(-1/c,0) is the rational function in fifth-generic.txt. With s=2 this is Christopher Sadowski's marked fifth input. The script fifth_identity.py reconstructs it by exact addition over Q(s,w), checks the ordinate of R, and checks the polynomial inequalities below.

Write L=s(s−2)bw+s−1 and A=L²(s²t−(s−2)²H). Both A and L² are polynomials in s,w with integer coefficients. On each of the cones s≥3,w≥1 and s≤−2,w≤−1 both A and L²−A are strictly positive. The check translates the vertex to zero using nonnegative coordinates and expands both polynomials. Every nonzero coefficient and the constant coefficient are positive. In the first cone the respective constants are 8 and 7913, and in the second they are 2856 and 625. Consequently 0<s²t−(s−2)²H<1. For integral s,w this excludes an integral H, at every height.

More generally, if s=u/d is in lowest terms, positive d, and t,b, and the mark of R are integers, then 2w/d² is an integer. Indeed the mark gives d|v, and the identity for b gives (u−d)|2v. Since gcd(d,u−d)=1 these together imply that d(u−d)|2v. Thus for d≥2, |w|≥d²/2. On s≥3,w≥1 both A and L²−2wA are positive by the same coefficient test. On s≤−5/2,w≤−1 both A and L²+2wA are positive. Therefore 0<d²(s²t−(s−2)²H)<1 on these rational cones, which again excludes integral H. The only negative slopes above −5/2 which could yield four marks, those with −5/2<s<−1, have D=(s²−1)(s²+4s−1)<0 and P=(s−1)(s+3)<−1. For nonintegral s one has w≤−2 there, so Dw²−4Pw+4<0. The exceptional integer s=−2 was already excluded. A root cannot lie in [−1,1] when b>1 and v≥2: the root equation would require b=v s²(s+1)/(s−1)−2s−1≤1, with s=1 ruled out directly. Thus a rationally split model on which this fifth mark could be an integer must have 1<s<3, with the known specialization s=2 included.

For every distinguished signed integral slope with 2≤|s|≤5000 except s=2, a separate resultant and quadratic-irrational continued-fraction enumeration checked all eligible w at every height. It checked 12,495 four-mark parameter instances and found no integral finite H. For the remaining nonintegral slopes 1<s<3, the all-height check covered all 8,770 reduced slopes with denominator at most 120 and isolated 280 four-mark parameter instances. None gave an integral H.

For this last computation put h=2w/d². Then L'=4dL=u³(u−2d)(u+d)h²−2u(u−2d)(2u+d)h+4(u−d) and N'=32d²L²H has integer coefficients. For integral H one has L'|N'. The resultant with respect to h equals

$$
2^{14}d^4 u^{12}(u-d)^3(u+d)^4(u^3-u^2d-ud^2-d^3)^2.
$$

The factors of the odd parts of u and d may be removed. Indeed L'≡−4d modulo u and u²h≡4 modulo d follows from integrality of b, whence L'≡4u modulo d. This bound gives a finite limit for |h|. Setting P'=(u−d)(u+3d), D'=(u²−d²)(u²+4ud−d²), Y=2y, the split conic becomes (D'h−4P')²−D'Y²=−128d³(u−d). A rational Y whose square is integral is an integer.

For each norm equation X²−DY²=n the program considers g=gcd(X,Y), g²|n, M=|n|/g², and all z²≡D modulo M. One has (X/g)≡z(Y/g) modulo M since Y/g is invertible there. The reduced fraction p/q with q=Y/g and p=(X/g−zq)/M approximates (√D−z)/M with error 1/(q²(X/Y+√D)), strictly below 1/(2q²) for positive X,Y and √D>2. Thus it occurs in the ordinary continued fraction, whose convergents are enumerated through the proved denominator bound. Square discriminants and zero coordinates are handled separately. The scripts check directly enumerated smaller rectangles, forced marks, the resultant, and positivity; intermediate arrays are archived as compressed JSON Lines.

For the first non-Andrašek integral example on s=3 (t=16871) the independent pairwise norm-equation projection completed to 10^1000, giving exactly the four positive inputs 16871, 22791, 151843 and 449615 in this range.

The exclusion concerns the single group element specified above on each distinguished-root chart, leaving open other group elements and nonintegral distinguished slopes with denominator greater than 120 in the interval (1,3).
