# No six-input chart has a pair of ratio numerators at most 128

For distinct positive marked inputs \(x<u\), write \(u/x=t/s\) and the ratio of positive ordinates \(y(u)/y(x)=m/n\) in lowest terms. Across every positive primitive integer chart for which both \(t\le128\) and \(m\le128\) occur, the complete lists of positive inputs have size at most five. Thus any six-input example satisfies \(\max(t,m)>128\) for every one of its fifteen marked pairs. There is no bound on the input multiplier, absolute ordinates, or coefficients.

The exact minima of \(\max(t,m)\), for a pair selected on a curve with at least the indicated number of marks, are as follows. Each displayed primitive model and pair is the unique minimizer.

| Required positive marks on the curve | Minimum | Primitive coefficients | Inputs | Ordinates |
| ---: | ---: | --- | --- | --- |
| 2 | 10 | \((6,61,1361)\) | \(4,9\) | \(5775,19250\) |
| 3 | 14 | \((1,137,148)\) | \(2,13\) | \(495,6930\) |
| 4 | 20 | \((1,7,22)\) | \(2,17\) | \(45,900\) |
| 5 | 26 | \((1,2,53)\) | \(8,25\) | \(255,1326\) |

## Exhausting the four ratios

The source loops over all 25210441 pairs of reduced fractions \(t/s,m/n>1\) with the stated numerator bounds. If the absolute inputs are \(hs,ht\), write \(A=ha,B=hb,C=hc\). The least possible strictly increasing positive integer triple is \((1,2,3)\); the three factors \((1+kt)/(1+ks)\) strictly increase with \(k\). Comparing their product at that triple and at infinity, then bounding \(A\) by the strict cubic inequality in [the reconstruction proof](TwoInputOrdinateRatios.md), leaves 94402 possible fraction pairs. Cofactor values are tested without requiring the raw triple to be primitive; its gcd recovers \(h\) uniquely.

Given \(A\), put \(F=n^2(1+At), W=m^2(1+As), L=Ft^2-Ws^2\) and \(J=Ws-Ft\). A solution requires \(L>0\) and
\[
 (LB-J)(LC-J)=FW(t-s)^2=K,\qquad 0<LB-J<LC-J .
\]
Let \(g=\gcd(L,J),\ell=L/g,j=J/g\). We require \(g^2\mid K\). The two remaining factors after division by \(g\) are both congruent to \(-j\pmod\ell\); consequently \(K/g^2\) must be coprime to \(\ell\) and congruent to \(j^2\pmod\ell\). The smaller factor ranges from \(\ell(A+1)-j\), or one if larger, to \(\lfloor\sqrt{K/g^2-1}\rfloor\). For a short interval the verifier tests the single residue directly. For a long interval it factors the five known positive numbers \(m,n,t-s,1+As,1+At\), removes twice the valuations of \(g\), enumerates each permitted divisor and tests the complementary residue. Both original cubic products and their square roots are checked at the end.

The primary enumeration visits 406700771 consecutive residue candidates and 44088198 in-range divisors. It finds 75297 raw scaling identities, of which 144 marked pairs on 137 primitive charts satisfy both square conditions. A second full enumeration through numerator 80 tests each of 971221974 middle coefficients directly using the linear equation for \(C\). It independently reproduces all 30644 raw identities and 73 positive pairs in that subrange, including the complete enumeration needed for all four sharp minima above.

## Unbounded inputs on every recovered chart

The unchanged complete norm-orbit solver checked 640 square classes on the 137 primitive charts and recovered 323 positive inputs. Exactly 100 charts have two positive inputs, 27 have three, eight have four and two have five. The two five-mark charts are \((1,2,53)\) and \((1,5,26)\). The paper uses the complete actual input lists on these finite curves when testing whether a curve contains six at any scale.

Run `node verify-bounded-ratio-height.mjs` next to the receipt to reproduce the fraction search, independent smaller box and every complete fixed-chart list.
