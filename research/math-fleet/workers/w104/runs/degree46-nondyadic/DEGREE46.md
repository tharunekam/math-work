# The degree-46 non-dyadic lift of base exponent three

Put q=2^23 and d=17592209113088. Multiplying d by 2^25 modulo q²−1 gives q+11, so both powers have the same derivative-fibre sizes. All six original derivative values were checked directly. Write the field as F_q[w]/(w²+w+1), with F_q represented modulo z^23+z^5+1. Encode a+bw as a+2^23 b. The residue polynomial is irreducible by Rabin's prime-degree test, and the tower polynomial is irreducible since the absolute trace of 1 is one. The inputs are 853487713262, 853487713263, 1450682257262, 1450682257263, 1583961835552 and 1583961835553. The common derivative output for d is 12084811. For q+11 it is 10796446.

For any odd m, write q=2^m and use this quadratic tower over F_q with the appropriate ground modulus. To construct witnesses with output Y=R+βw, write x=A+uw, t=x²+x, v=u²+u and N=t(t+v). Since x^q=x+u, the derivative of x^(q+11) is (t+1)^4+u(t⁵+t⁴+t³+t+1). Adding its conjugate gives for u outside F₂

    N²+(v²+1)N = v⁴+v³+v²+1+v³/u+β/(uv).

For odd m, v≠1 because w²+w=1 has no ground-field solution. For each u and fixed β≠0, solve this quadratic and write t=v(p+w), giving p²+p=N/v²+1 and A²+A=vp+u². All three equations admit a constant-time lookup after one F_q Artin–Schreier table is built. Sort by the real output R up to R↔R+β via conjugation; normalize and deduplicate the input pairs {x,x+1}. With β=1 a third pair is found at u=188822. Compile imaginary.cpp with C++17 and run it. Independently, python3 replay.py uses carryless multiplication and direct exponentiation with the original exponent and verifies the exact powers in witness.json.

This witness also proves that x^(2^m+11) has differential uniformity at least six for every positive odd multiple m of 23. The degree-46 witness field embeds in GF(2^(2m)); on that subfield the 2^m-power automorphism is precisely the 2^23-power automorphism. The same conclusion holds under every cyclic output Frobenius shift and, when the power is a permutation, under inversion.
