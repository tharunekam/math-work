# Fresh period-2520 divisors for the full exponent plane

This explicit refinement forces composite values of 1+m*2^k*3^l on at least **754986692718007/852336259891200 = 88.57850219986891%** of the entire nonnegative exponent plane. The original ordinary and exterior prescriptions are preserved. The recentered version is simultaneously an E-th power for the 828-digit product E of the 290 previous degrees; it certifies **377606508256573/426168129945600 = 88.60505554574767%**. Both constructions also preserve the separate missed-share bound of 3.501624832605778e-11 on the moving 720 stripe.

Run `node stripe_720_full_fresh2520.mjs` for the original progression and `node stripe_720_full_fresh2520.mjs --powers` for the centered construction. The period argument may be 360, 720, or 2520. For the eight explicit new exponent pairs and the 122,343 individual centered roots, first run the authenticated ordinary exporter and then the full root check.

```sh
python stripe_720_power_centers_export.py /tmp/w74-7735.json
node stripe_720_full_fresh2520.mjs --roots /tmp/w74-7735.json
```

## New divisors and exact phases

For each prime p at most five million outside the 84,202 previous pencils, compute the joint order n of 2 and 3 modulo p. Put h=gcd(n,2520) and require q=n/h to be a prime outside the 13 ordinary primary coordinates. The 25,566 resulting p are automatically distinct from every ordinary divisor, since those have joint order supported on the ordinary coordinates. Allowing 7 in h yields new low-order conditions. The program reconstructs each field direction and low character (h,A,B). Its deterministic choice of c gives the single equation A*k+B*l=c modulo h. The numerical choice of c uses a bounded coarse residue table from the 23 ordinary phases dividing 2520; its SHA256 and every modular equation are then checked with exact integers.

For the original construction take the retained q-center (s,t) in the normalized 288 and 720 coordinates, using the previous default when absent. The high subgroup target is obtained by raising 2^(267+288s)*3^(720t) to h times the inverse of h modulo q. The low subgroup target is the element for character c raised to the inverse of q modulo h. Multiplying these targets and prescribing the negative inverse gives the new multiplier modulo p. For the centered construction only the low target is retained. The new local multiplier then has order dividing 2h, coprime to E. The checker solves the low and high congruences together for a genuine exponent pair and verifies the divisibility of both multipliers for each new prime.

## Global count and new exponent classes

On each coarse tile the active q-directions are counted once each. Rows with the same direction can have different low supports. An occupancy marker takes the union of these supports before the pencil cardinality formula is applied. At T=2520 there are 101,941 possible directions and 68 with multiple prime prescriptions. The ordinary prime and prime-square contributions and the large-degree rational bound are the same validated constructions as in the previous full-plane replay. The reduced rational receipts include all intermediate totals.

The packet also gives eight coprime positive exponent pairs outside the old protection. For each, the verifier checks all 12,575 earlier ordinary affine rows and all 84,202 earlier exterior phases. It additionally reconstructs the original exterior multipliers themselves and tests direct modular exponentiation. Examples include (1,19) with p=19853, m=15218 mod p; (9,17) with p=5741, m=4145 mod p; and (9,35) with p=1499, m=303 mod p. Each membership and nonmembership repeats on adding a common multiple of all p-1 to either exponent. Thus these examples certify new infinite rank-two exponent classes independently of the comparison between aggregate lower bounds. The word new here refers to the preceding finite list of divisors and grids. The unrestricted Erdos203 goal remains open.
