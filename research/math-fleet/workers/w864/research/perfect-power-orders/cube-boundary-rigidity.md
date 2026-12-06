# Sharp rigidity at the cube divisor boundary

Suppose 1+bL³=(1+LA)(1+LB), with L≥2 and 1≤A≤B integers. If L≥(b+1)², there is an integer c with b=c³, A=c, and the two factors are exactly 1+cL and 1−cL+(cL)². Every b≥2 attains the last possible exceptional L=b²+2b.

Expansion gives A+B=jL and AB=bL−j. Since AB≥A+B−1, j≤b. Also AjL≤2AB<2bL. Set t=Aj−b; then t<b and

    tL=A²−j.

If t<0 this forces L≤j−A²≤b−1. If t=0 then j=A² and b=A³, giving precisely the displayed pair. In the remaining case 1≤t<b,

    L=(b+t)²/(t j²)−j/t ≤ [(b+t)²−1]/t ≤ b²+2b.

For the last inequality multiply by t and use (t−1)(b²−t−1)≥0 for 1≤t<b. At j=t=1, A=b+1 and B=L−A give the advertised nonidentity pair when L=b²+2b. The threshold is therefore sharp for each b≥2.

## Improved prime-power valuations

Write k=vℓ^a with ℓ prime and ℓ∤v, M=4a. Assume k is not a cube and ℓ>(v⁴+1)². Every proper divisor d>1 of 1+k⁴ satisfies

    v_ℓ(d−1) ≤ floor(2M/7)=floor(8a/7).

Indeed the earlier elementary cube bound gives w=v_ℓ(d−1)≤floor(M/3). Set L=ℓ^w, m=M−3w and b=v⁴ℓ^m. For w>2M/7, the integer 7w−2M≥1 implies L≥(b+1)² by the prime-size assumption. The complementary divisor is also 1 modulo L, so rigidity forces b to be a cube. Then k⁴=bL³ is a cube and so is k, a contradiction. The claim for w=0 is immediate.

For k=2^a, 3∤a, the conclusion 7w≤8a also holds without the large-prime assumption. Here M=4a and m≥1. If 7w>2M then L≥2b². For b≥4 this exceeds b²+2b. For b=2 equality at the exceptional boundary requires w=3 and M=10, impossible for M divisible by four. In the remaining b=2 cases with L≥2b² one has L≥16. Thus rigidity again forces a cube. For any even M≥2 not divisible by three, the same argument shows the only possible exception to 7w≤2M is M=10, L=8. Its factors 25 and 41 attain that exception.

For a composite N with base-three Fermat order dividing k⁴, the reduction-kernel argument in general-exponent.md transfers these bounds to the ℓ-component of the order. In particular, for powers of two with 3∤a the fully equivalent test uses exponent 2^floor(8a/7) rather than 2^floor(4a/3). For prime N the quadratic nonresidue argument in third-exponent.md excludes this short congruence. None of these restrictions exhibits the required composite witness.

Run `node cube-boundary-rigidity.js`. The verifier includes an independent proper-divisor enumeration, both orientations of actual factors, and one thousand-scale sharp boundary examples.
