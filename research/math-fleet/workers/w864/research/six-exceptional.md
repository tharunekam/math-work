# The exceptional divisor for k=6L

Here L is an odd prime and a hypothetical composite base-3 Fermat hit N=(6L)^4+1 has a nontrivial D=gcd(N,3^1296-1) with D=1 mod L. In the large-prime multiplier setting D is odd, and every prime factor is 1 mod 8 because it divides N. Set c=(D-1)/L. Then 8|c and cL=-1 mod D. Multiplying the relation (6L)^4=-1 mod D by c^4 gives D|c^4+1296. Since D is odd it divides G=gcd((c/2)^4+81,3^1296-1). Consequently L=(D-1)/c<=floor((G-1)/c). Across all 1250000 positive multiples of eight up to 10000000, the maximum value of this explicit bound was 1454169, at c=196064. Therefore for every hypothetical exceptional prime L>1454169 one necessarily has c>10000000. The inequality uses the full fixed power and no factorization. The maximum is an upper bound, not an asserted attainable L.

A separate construction takes any nonempty subset of the ten odd parts of cyclotomic values Phi_d(3) for 8|d|1296. They are pairwise coprime, verified during CRT inversions. For each component choose an odd power (1,3,5,7) of 3^(d/8) as the residue of 6L, so (6L)^4=-1 modulo that entire component. The four roots and all exact factor identities are checked by the code. Let D be the product. Then the positive residue L mod D is the only possible L between 33333333333 and D-1 satisfying L|D-1. Across 1014 qualifying subsets and 9765480 classes, without requiring L prime, five large L survived. For each, N was tested directly and failed. They are precisely the previously constructed bases k=g(g^4-1), g=3^(d/24), from the one-component choices d=144,216,432,648,1296. A composite cyclotomic component can have additional roots modulo its separate prime factors. The search only asserts coverage of the stated aligned choices.

Replay using Node.js with reciprocal-six.js and aligned-six.js. The receipt gives all large candidates and their exact Fermat residues.

{
  "reciprocal-six.js": "07c7fa4638d709ac6aaa1b396391de84f6412e7a",
  "aligned-six.js": "50971b404b0d9853a7264fccb8b48b60ca6e8a83",
  "six-structured-extensions.json": "af007618ef77f0b9ed76526c4571c3d6aa1d62b3"
}
