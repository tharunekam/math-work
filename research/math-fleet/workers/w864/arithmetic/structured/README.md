# Independent exact searches for MSE 3336724

Both programs were run with exact BigInt modular arithmetic. The first scans the full smooth box by a recursive prime-power enumeration and tests forced factors of odd powers. The second builds the same smooth box in successive disjoint prime layers, tests all smooth numbers (including odd multiples of 3), and tests each odd power directly against its entire modulus in a differently ordered enumeration. It computes modular exponentiation left to right. The first computes it right to left.

The smooth box comprises every positive k with largest prime factor at most 11 and 200000000000 < k <= 10000000000000000. Exactly 127541 numbers occur. For 4716, 3^(k^4) is 1 modulo k^4+1. Each of those 4716 moduli is prime. The attached UTF-8 list gives k followed by q:a witnesses, one for each distinct prime q dividing k. For e=k^4 and N=e+1, these bases satisfy a^e=1 mod N and gcd(a^(e/q)-1,N)=1. Thus the exponent of the unit group contains the entire q-primary part of e for every q dividing e. It is a multiple of e and at most phi(N), which forces primality. The independent script recreates and optionally byte-compares the complete list.

For k=s^j with j odd and at least 3, s^4+1 is always a proper divisor of k^4+1, certifying compositeness. In each row exclude k<=200000000000. The bit length condition applies to k.

| s range | Maximum bits | Number of (s,j) | Full congruence passes |
| --- | ---: | ---: | ---: |
| 2 through 5000 | 160 | 28156 | 0 |
| 2 through 32 | 400 | 1697 | 0 |
| 33 through 330 | 260 | 4651 | 0 |

The boxes can overlap. Distinct pairs can yield identical k. These results leave unrestricted existence open.

Replay using Node.js:

    node structured-scan.js
    node verify-structured-scan.js smooth-prime-witnesses.txt

Detached source objects in tharunekam/math-work:

{
  "structured-scan.js": "5a9cc692fcc30103e1043076898e38cc394f2e05",
  "verify-structured-scan.js": "3e88389be3675b6beeed42cce82136ed46d7ea9b",
  "smooth-prime-witnesses.txt": "cd4e6efd18f1e91e5f6517a45e505c6219729a5f"
}
