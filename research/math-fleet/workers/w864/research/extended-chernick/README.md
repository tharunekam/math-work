# Excluding all eligible parameters in extended Chernick families

For ranks 8, 12, 16 and 20 no positive parameter m with 2^(r−4) dividing m gives a fourth power plus one in the family N_r(m)=(6m+1)(12m+1)∏_{j=0}^{r−3}(18·2^j m+1). Factor primality is unnecessary. The four-factor case provides a previously known control. The earlier W864 records treat all universal forms up to rank six. The registered base-3 pseudoprime question allows other factorizations.

Put t=m/2^(r−4) and F(t)=N_r(m)−1. At each listed rank F has square leading coefficient. Determine the rational polynomial part Q of its square root by matching coefficients down to degree d=r/2 in Q². Clear denominators with D and put R=DQ, U=D²F−R². The checker verifies deg U<d. Set g=gcd(D,R₁,…,R_d), and let b be the least distance of R₀ to a multiple of g. It is positive in every row below. If F(t)=z² for z≥0, then |Dz−R(t)|≥b. For every integer t≥T the exact coefficient sums in the code give R(t)≥R_d t^d/2 and |U(t)|≤(∑|U_i|)t^(d−1)<bR_d t^d/2. These contradict |U|=|Dz−R|·|Dz+R|. This proves the entire large-parameter range by arithmetic inequalities.

Below T write F(t)=tJ(t). Its linear coefficient J(0)=9·2^(r−1)·2^(r−4) is supported only at 2 and 3. If F(t)=k^4, every other prime dividing t has valuation divisible by 4, since it does not divide J(t). Hence t=sx^4, where s=2^i3^j for 0≤i,j<4, x|k, and (k/x)^4=sJ(sx^4). For each s the program either finds a fixed modulus excluding all residues or enumerates every residue surviving its modular wheel up to floor(((T−1)/s)^(1/4)). The coprime wheel moduli partition all integers, and the final test uses unbounded integers if a candidate survives.

| Rank | First excluded tail parameter T | Distance b | Entire branches removed by one modulus | Actual wheel visits | Exact survivors |
|---:|---:|---:|---:|---:|---:|
| 4 | 2 | 1 | 15 | 0 | 0 |
| 8 | 505 | 2599 | 14 | 4 | 0 |
| 12 | 178829644858 | 1160141 | 15 | 4 | 0 |
| 16 | 12630975543041210730824673 | 243095437 | 15 | 109 | 0 |
| 20 | 58063412482275876379299367862673248207103723 | 4488674819 | 15 | 872310 | 0 |

Run `node verify.cjs` to reconstruct the entire archive. All integer coefficients and branch bounds are in verified.json. Sources for the family are https://oeis.org/A318646 and https://www.maths.tcd.ie/EMIS/journals/JIS/VOL5/Dubner/dubner6.html.
