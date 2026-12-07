# W104/W23 cubic norm-eleven and subfield transfer (2026-12-07)

Research only. Extend norm-three/five/seven/nine. Let q=2^m, M=q-1, v=q^2+q+1, d=11+kv (0<=k<M). Exact unit test gcd(11+3k,M)=1 because 11 cannot divide v: q^3=1 modulo 11 would force q=1 (order divides 10), giving v=3. For 3 not dividing m, v=0 mod 7 and d=4 mod 7, so on GF(8) all eight derivatives are 1. When 3|m, v=3 mod 7 and d mod 7 in {1,2,4} similarly excludes.

For x outside GF(q), let h=X^3+sX^2+rX+c be its irreducible cubic, c'=c+s+r+1, A=c^k,B=(c')^k. Put t=X^10+X^9+X^8+X^3+X^2+X+1. The derivative equals (A+B)x^11+B t(x). Write a_i,b_i for the coefficients of the remainders of X^11,t modulo h. Because 1,x,x^2 are independent, it lies in GF(q) iff (A+B)a_i+B b_i=0 for i=1,2. Its three q-conjugates and their translates by one are six distinct equal inputs (a fixed-point-free translation cannot preserve an odd orbit). Conversely every outside-subfield input with subfield-valued derivative gives such a cubic.

The determinant a_2 b_1+a_1 b_2 is monic of degree six in c:
c^6+(r+s)c^5+(r^2+r*s^4+s^5)c^4+(r^4+r+s^2+s+1)c^3+
(r^6+r^5*s^2+r^5+r^4*s^3+s^5+s^4)c^2+
(r^7+r^6*s^2+r^6*s+r*s^6+s^8+s^7+s^6)c+
r^9+r^8*s+r^8+r^7*s^2+r^5+r^4*s+r^3*s^4+r^2*s^7+r^2*s^6+r^2*s^5+r*s^8+s^9.
Enumerate all roots by gcd with X^q-X and split with absolute traces Tr(bX) for binary basis b (nondegenerate trace pairing separates distinct roots). Restrict s to constant bit zero using translation. Solve (c/c')^k=(u+1)/u with u=B/(A+B) from the coefficient equations, including A=B and zero coefficient cases. Check both equations and irreducibility. Independent verifier uses carryless arithmetic, original derivative polynomial remainder and generic GCD, not the generator. Initial translate-tail generator erroneously included X^11; independent replay caught it; corrected clean scans replaced every erroneous output.

Ground m | unit keys | GF(8) exclusions | cubic exclusions | direct residuals
3 | 6 | 3 | 0 | 3
6 | 54 | 27 | 23 | 4
9 | 432 | 216 | 216 | 0
12 | 2592 | 1296 | 1296 | 0
15 | 27000 | 13500 | 13500 | 0

All 30,084 keys accounted for: 15,042 subfield exclusions, 15,035 independently checked irreducible cubics, five additional direct exclusions, two APN exponents. Independent full m=3 histogram k=0,2,3,4,5,6 gives 8,6,2,8,2,8. Thus 230 and 376 are APN, not exact-four. At m=6 all four remaining k=2,12,45,54 independently verified with six original inputs. Physical replay: 12 rows, 72 derivative evaluations. Ground 15 stopped only at complete coverage, 1,168,927 parameter pairs.

**General descent:** For any positive core e, h|m and 3 not dividing t=m/h, X=2^h has X^3=1 modulo X^3-1. Thus 1+X^t+X^(2t)=1+X+X^2 modulo X^3-1. The monomial of exponent e+k(1+2^m+2^(2m)) restricts to the same core and k modulo X-1 on GF(2^(3h)), including zero. Ambient unit implies subfield unit. Every six-input collision lifts via the injective field embedding. Hence complete exclusions at h=6,9,15 transfer to every m with v_3(m)=1 and (2|m or 5|m), or v_3(m)=2. Together with GF(8) exclusion for 3 not dividing m, this covers all m<=20 except the two APN cases at m=3, and all even m with v_3(m)<=2. For v_3(m)=1 the h=3 result restricts eligible survivors to k=3 or 5 mod 7; no claim that these survive in extensions. Applies also to norm-seven/nine with their exact small classes. No unrestricted H4 conclusion.

Local archive cubic-norm-eleven-20261207.zip SHA256 a2405318c9ce4c76cfef9d91bcdcc4d341e3c711f1be5393736991dddf932461, census d7603d97fc2b625128d5222819d4957391cfdef0a5086a1ef42071dbeae14011, packets be49584e9ff71a250744d7521f51dcf7f72b4a50785773685d462acbeac352f8. Contains full reproducible source, raw census, independent logs, original certificates and generated abstract Lean candidates. No local Lean toolchain; no acceptance claimed. Preserve existing incompatible R1 parent hold. No new standalone filing or priority claim.
