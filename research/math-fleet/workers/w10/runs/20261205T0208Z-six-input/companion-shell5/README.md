# Sadowski’s companion generator at height five

Let t be a positive integer and s an integer of either sign satisfying s²=33t²+46t+17. Put b=12t+7 and c=12t²+19t+8. On y²=(x+1)(bx+1)(cx+1), take P=(0,1), Q with abscissa 4t+1 and ordinate 4(2t+1)(3t+1)(4t+3), and R with

    x(R)=(21t+13+3s)/2,
    y(R)=[972t³+2043t²+1458t+351+(180t²+249t+87)s]/2.

For every |m|+|n|+k=5 with k>0, and every rational two-torsion translate T (including the identity), the abscissa of mP+nQ+kR+T is finite and nonintegral. This gives no new positive mark. Restriction k>0 removes simultaneous sign duplicates; the abscissas for k<0 are the same after negating m,n,k. The case k=0 was covered by the separate pure-lattice certificate. The earlier archived runs covered the companion at heights through 4: historical generation blob a922779ed5de52db196d9dd7bc0a5d3bbbe548c4, degree-four receipt blob f041dce9c67ca149668834333ac453b02f65faf9, in tharunekam/math-work. There are 41 distinct vectors and 164 distinct rational abscissas here. This does not treat larger words or extra points appearing solely on a specialization.

## Rational conic coordinate and complete tail bound

Take v=(s−27)/(t−4) and h=v²−33, giving

    t=4+(310−54v)/h,       s=27+v(t−4).

The exceptional points (4,27) and (4,−27) correspond respectively to v=155/27 (tangent) and v=∞. Once m,n,k,T are fixed, the abscissa f lies in Q(v). run.py computes it by exact addition on the monic scaled model X=bc x, Y=bc y, and translates by the branch-root involution. The arrays in charts/ contain primitive integral numerator and denominator coefficients in descending order.

The two points h=0, conjugate over Q, correspond to large t. If f has a pole there of order j>0, subtract a t^j + b s t^(j−1) with rational a,b chosen to cancel the highest coefficient at both places. The system is nonsingular: at h=0 the numerators of t,s have respective nonzero ratio s/t=v, and 1,v form a basis of Q[v]/(h). Repeat until the remainder is regular at h=0. On this finite shell the only subtraction orders needed were one. Take M clearing all these rational coefficients and let w=M times the regular remainder. If t,s,f are integers then w is an integer. Reduce w=N/D modulo h to get α+βv with α,β rational and D invertible modulo h. If β≠0, choose the integral polynomial g obtained by clearing denominators in (W−α)²−33β²; it has no integer root. If β=0 take the integral multiple of W−α.

The numerator E=D^deg(g) g(N/D) is divisible by h. For any t≥60 on either branch, |v|≤8 and |h|≤742/(t−4). Write ||p|| for the sum of coefficient absolute values weighted by 8 to their exponent. Compute UD=1+Vh with U degree less than two. For t>4+1484||V||, |D|>1/(2||U||). Thus

    |g(w)| ≤ [742/(t−4)] ||E/h|| (2||U||)^deg(g).

The recorded bound makes this strictly less than one, contradicting its nonzero integer value at a putative integral abscissa. In the linear g case an integral root must be ruled out: remove every h from E and apply the same modular inverse lower bound to the remaining polynomial, which is then nonzero on the tail. Rational v cannot equal a root of h. No E vanished identically on this shell, and the denominator lower bound rules out large-parameter poles. The largest primary cutoff has 213 decimal digits, but the Pell recurrence makes the number of candidate parameters small.

For finite t, the equation is (33t+23)²−33s²=−32. For w=33t+23>0 and |s|≥23, multiplication by 23−4√33 sends positive (w,|s|) to (23w−132|s|,23|s|−4w) with both entries positive and smaller second entry. The first sign follows from 33s²>32·529, the second from w/|s|<√33 and descent from w/|s|>11/2. At |s|≤22 the only positive pairs are (1,1),(10,2),(34,6),(109,19). Forward powers, followed by w≡23 mod 33 and w>23, exhaust every positive t. The primary run evaluated each candidate on both signs of s using homogeneous rational-coordinate arithmetic, including the two base points. It made 13,298 chart-specialization checks and found neither poles nor integral outputs.

## Independent certificate

replay.py recomputes every generic function by ordinary chord-and-tangent addition in the original x,y model with a separate multiplication schedule. It verifies all 164 distinct normalized functions and the regularization/subtraction coefficients. It then proves a different tail bound by bracketing each of ±√33. Given d=2^k and the signed integer a obtained by rounding d·(±√33) toward zero, the interval |dv−a|≤2 contains an open neighborhood of radius 1/d about the relevant root. For every t>max(60,4+149d), v lies in that interval because |v−(±√33)|=|h|/|v+(±√33)|<149/(t−4). The sign of v there equals the sign of s.

For each of the polynomials D^deg(g)±E, expand d^n p((a+z)/d) exactly in z. A constant term greater in absolute value than the sum of the other coefficients weighted by 2^i proves strict constant sign throughout |z|≤2. Matching signs give |g(w)|<1 and D nonzero. In the linear case a third such check on E with all h factors removed rules out its rational zero. Each branch stores an actual accepted dyadic enclosure. No floating-point comparison is used.

The independent finite enumeration descends by the squared unit 1057−184√33 until |s|≤1041; positivity for |s|≥1042 follows from 33s²>32·1057² and strict descent from (33·184²−1056²)s²>32·184². This unit preserves w≡23 mod 33. All finite candidates up to the independent cutoffs are checked directly on the original elliptic curve using rational arithmetic, including good fibers where a particular chord formula could require the point-at-infinity branch. replay-summary.json records the actual checks and outcome; replay.json.gz records all 328 branch enclosures.
