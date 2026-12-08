# The longest arithmetic progression of original eligible Fibonacci shifts has length six

Let S={F_s+F_t²:s,t≥2 and at least one Fibonacci value is odd}. **There is no nonconstant seven-term arithmetic progression in S, at any starting point or common difference.** The six consecutive integers 2 through 7 are in S. Consequently the largest number of positions in an arithmetic progression of inputs that can *all* have the same original odd prime summand (i.e. a whole progression, with no omissions) is exactly six. For a fixed odd prime p the six inputs p+2,…,p+7 attain it. The registered conjecture allows a different prime at every input and remains open.

This is a written proof with a finite exact integer certificate, external to the Lean kernel until its formal components pass. The earlier `consecutive-shifts/CONSECUTIVE-SHIFTS.md` gave the d=1 case. The estimates and certificate here treat every positive integer step.

## Steps through 30 million

Suppose x,x+d,…,x+6d are in S with d≤30,000,000. Choose a pair of actual eligible indices for each row. Apply W47's kernel-checked PatternReduction.joint_reduction with K=45 and B=180,000,000; F_42=267,914,296>B. The seven values cannot lie in a translate of {0}∪{F_i:i≥2}. Indeed a four-term progression of ordinary Fibonacci entries whose greatest is F_j for j≥5 has common step at least F_(j−2), whereas F_j=2F_(j−2)+F_(j−3)<3F_(j−2). If the greatest is at most F_4 the entire set is {0,1,2,3}. A translate of positive Fibonacci squares does not contain even a three-term progression, since every successive distinct square more than doubles (F_j/F_(j−1)≥3/2 for j≥3). Thus all seven rows lie in the rectangle 2≤s≤90, 2≤t≤45. It contains 3,407 distinct eligible values. Test every pair a<b in the sorted rectangle with b−a≤30,000,000 as candidate first and second terms, requiring the five remaining exact values in the same set. All 176,188 candidate pairs fail. The executable uses unbounded integer arithmetic for every shift.

## The large-step normalization

Now d>30,000,000. Write φ=(1+√5)/2, β=(1−√5)/2 and fix n with φ^n≤d<φ^(n+1). Since φ^35=9,227,465φ+5,702,887<30,000,000, n≥35. For a row with indices s,t, Binet gives
    
    5(F_s+F_t²)=√5 φ^s+φ^(2t)+e(s,t),
    e(s,t)=−√5 β^s−2(−1)^t+β^(2t).

Thus |e|<6 and the difference between two errors is <11, since 2√5+6<11. The following step keeps the finite search independent of the starting value x, which can be arbitrarily larger than d.

There are fourteen exponents in the seven chosen representations. Among the fifteen disjoint integer bands [n+20+16j,n+35+16j] for j=0,…,14 at least one is empty. Let m be one above the upper endpoint of any empty band. In each row split the two positive leading terms into a high sum H_i, with exponents ≥m, and a low sum with exponents ≤m−17. All seven high sums are equal. Otherwise (H_i−H_j)/φ^m is a nonzero algebraic integer in Z[φ]. Its conjugate has absolute value ≤4√5<9 because each conjugated exponent after division is nonnegative and |β|<1. Its nonzero algebraic norm is an integer, so |H_i−H_j|≥φ^m/9. Yet the low difference has absolute value ≤9φ^(m−16); the observed full difference plus error is ≤30d+11≤71φ^n. These bounds contradict one another: φ^16>162, m≥n+36 and φ^36>1278. The program checks the strict rational inequalities using φ>8/5.

Subtract that common real high sum and divide each row by φ^n. Replace every remaining term whose exponent relative to n is below −38 by zero. Every retained exponent is at most 260 relative to n (the actual upper bound from the bands is 243). The seven resulting central values are members of
    
    P={√5 A+B : A,B each either zero or φ^j for −38≤j≤260}.

If the squared term is retained, its relative exponent b has b+n even. If both terms are retained, it is impossible for a+n to be divisible by three while b+n is divisible by six: this is exactly the original parity condition. A zero entry is deliberately allowed without parity restrictions because a genuine term could have been removed. The total error per normalized row is at most 6φ^(−35)+4φ^(−39)<1/10000. Therefore seven actual rows would give a seven-term progression of real centers with step ξ=5d/φ^n in [5,8.1], each center within 1/10000 of an element of the corresponding P for the *same* n mod 6.

## Exact finite exclusion in each of the six phases

Set Q=10000. Work in the integral basis (1,φ), multiplying by √5 via (a,b)↦(2b−a,2a+b). All exponents, including negative ones, are generated exactly by the unit relation φ²=φ+1. Let M=2^308 and z=floor(√5 M), checked by the two exact integer square inequalities. For each field element u+vφ the dictionary stores the integer floor of Q(u+v(M+z)/(2M)). Since |v|Q<2M is checked for each entry, the approximation error to Q(u+vφ) is <2 units, including rounding. Together with the discarded error, each true scaled row lies within 3 units of a stored integer. No floating-point approximation to the quadratic field is used.

For each phase take every increasing pair of dictionary integers y,z whose difference lies between 6·5Q−8 and 6·8.1Q+8. For each intermediate position j=1,…,5, search the sorted dictionary for an integer within 8 of y+floor(j(z−y)/6). This test is necessary: for genuinely compatible rows, the intermediate stored value differs from the linearly interpolated endpoint values by less than 6 units, and rounding that interpolation costs less than one more. Every possible endpoint pair in all six phases fails at some intermediate position. The exact candidate and rejection counts appear in seven-term-certificate.json. Integer binary search is used throughout this check. This rules out a seven-term progression for every large step.

For the lower bound, the six index pairs (2,2),(3,2),(4,2),(2,3),(5,2),(4,3) give shifts 2,3,4,5,6,7 in order. The certificate checks their parity and values directly.

Run `node certify-seven.cjs` to reproduce every finite check. The small-step exhaustive search, the signed quadratic-field bound and the lower-bound witnesses have separate outputs to make the boundary of the proof inspectable.
