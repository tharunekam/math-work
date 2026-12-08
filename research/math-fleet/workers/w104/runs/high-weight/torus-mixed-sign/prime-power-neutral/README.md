# Neutral prime-power period obstruction

Let s be an odd prime power, ord_s(2)=2k and 2^k=-1 mod s, k>=2. If s divides 2^m+1, then m=k mod 2k. Thus GF(2^(2k)) embeds into GF(2^(2m)). An inverse-ground exponent d=-1 mod (2^m-1) satisfies d=-1 mod (2^k-1). CRT with e=d mod s specifies its residue modulo L=(2^k-1)s. Any translation-stable six-point witness with all nonzero points of period dividing L transfers to every positive d in that residue class; zeros have zero positive powers. The opposite e residue is excluded by raising outputs to 2^k. No ambient enumeration needed.

Using the previously established two-slope parametrization, 113 nontrivial normalized unit residues across 12 prime power moduli below 50 were searched. The 20 explicit certificates below exclude their respective e and -e classes, including every nontrivial class modulo 5 and 17. Missing residues are not positive results. Retains prior W23/W104 credit; no priority claim.

For each p^a||N, let A,B,C be counts of locally surviving residues of sign +1,-1,neutral mod p. After the previously certified mixed-sign exclusions, exact remaining normalized count is (product(A+C)+product(B+C)-product(C))/2, by CRT and inclusion-exclusion. Across m=2..77 the additional exclusions relative to the mixed-sign union alone are 42201573394003311808690, nonzero in 35 dimensions. Other sieves may overlap. Independent finite audit: 10 field models, 120 period checks, 240 derivatives both signs, 140 separation inverses; direct count checks through m=18. Full local archive SHA256 b3993e74624d0bff8d0c939128f1f07d91d6fae892d15d01c26b8798e7b96aa3. Canonical Lean candidates uncompiled; universal H4 remains open.

## Certificate rows

```json
[
  {
    "s": 5,
    "m": 2,
    "polynomial": "0x13",
    "period": "15",
    "e": 2,
    "d": 2,
    "y": 1,
    "pts": [
      0,
      1,
      9,
      8,
      10,
      11
    ]
  },
  {
    "s": 25,
    "m": 10,
    "polynomial": "0x100009",
    "period": "25575",
    "e": 2,
    "d": 11252,
    "y": 1,
    "pts": [
      0,
      1,
      1044993,
      1044992,
      500264,
      500265
    ]
  },
  {
    "s": 25,
    "m": 10,
    "polynomial": "0x100009",
    "period": "25575",
    "e": 3,
    "d": 23528,
    "y": 1,
    "pts": [
      0,
      1,
      1044993,
      1044992,
      500264,
      500265
    ]
  },
  {
    "s": 25,
    "m": 10,
    "polynomial": "0x100009",
    "period": "25575",
    "e": 7,
    "d": 21482,
    "y": 555653,
    "pts": [
      377174,
      377175,
      365220,
      365221,
      829632,
      829633
    ]
  },
  {
    "s": 25,
    "m": 10,
    "polynomial": "0x100009",
    "period": "25575",
    "e": 8,
    "d": 8183,
    "y": 1,
    "pts": [
      0,
      1,
      1044993,
      1044992,
      500264,
      500265
    ]
  },
  {
    "s": 25,
    "m": 10,
    "polynomial": "0x100009",
    "period": "25575",
    "e": 12,
    "d": 6137,
    "y": 1,
    "pts": [
      0,
      1,
      1044993,
      1044992,
      500264,
      500265
    ]
  },
  {
    "s": 13,
    "m": 6,
    "polynomial": "0x1009",
    "period": "819",
    "e": 5,
    "d": 629,
    "y": 1186,
    "pts": [
      2506,
      2507,
      1234,
      1235,
      269,
      268
    ]
  },
  {
    "s": 17,
    "m": 4,
    "polynomial": "0x187",
    "period": "255",
    "e": 2,
    "d": 104,
    "y": 108,
    "pts": [
      107,
      106,
      252,
      253,
      83,
      82
    ]
  },
  {
    "s": 17,
    "m": 4,
    "polynomial": "0x187",
    "period": "255",
    "e": 3,
    "d": 224,
    "y": 119,
    "pts": [
      240,
      241,
      188,
      189,
      76,
      77
    ]
  },
  {
    "s": 17,
    "m": 4,
    "polynomial": "0x187",
    "period": "255",
    "e": 4,
    "d": 89,
    "y": 170,
    "pts": [
      116,
      117,
      182,
      183,
      45,
      44
    ]
  },
  {
    "s": 17,
    "m": 4,
    "polynomial": "0x187",
    "period": "255",
    "e": 5,
    "d": 209,
    "y": 198,
    "pts": [
      24,
      25,
      221,
      220,
      145,
      144
    ]
  },
  {
    "s": 17,
    "m": 4,
    "polynomial": "0x187",
    "period": "255",
    "e": 6,
    "d": 74,
    "y": 169,
    "pts": [
      155,
      154,
      39,
      38,
      107,
      106
    ]
  },
  {
    "s": 17,
    "m": 4,
    "polynomial": "0x187",
    "period": "255",
    "e": 7,
    "d": 194,
    "y": 109,
    "pts": [
      178,
      179,
      97,
      96,
      145,
      144
    ]
  },
  {
    "s": 17,
    "m": 4,
    "polynomial": "0x187",
    "period": "255",
    "e": 8,
    "d": 59,
    "y": 178,
    "pts": [
      107,
      106,
      252,
      253,
      83,
      82
    ]
  },
  {
    "s": 29,
    "m": 14,
    "polynomial": "0x10000003",
    "period": "475107",
    "e": 12,
    "d": 131063,
    "y": 2896236,
    "pts": [
      97437986,
      97437987,
      59425585,
      59425584,
      36948067,
      36948066
    ]
  },
  {
    "s": 37,
    "m": 18,
    "polynomial": "0x1000000201",
    "period": "9699291",
    "e": 6,
    "d": 3932144,
    "y": 28481513613,
    "pts": [
      44687486772,
      44687486773,
      50733499852,
      50733499853,
      58996396327,
      58996396326
    ]
  },
  {
    "s": 41,
    "m": 10,
    "polynomial": "0x100009",
    "period": "41943",
    "e": 9,
    "d": 36827,
    "y": 861877,
    "pts": [
      913444,
      913445,
      991439,
      991438,
      722607,
      722606
    ]
  },
  {
    "s": 43,
    "m": 7,
    "polynomial": "0x4021",
    "period": "5461",
    "e": 3,
    "d": 5206,
    "y": 11840,
    "pts": [
      12074,
      12075,
      12361,
      12360,
      8034,
      8035
    ]
  },
  {
    "s": 43,
    "m": 7,
    "polynomial": "0x4021",
    "period": "5461",
    "e": 14,
    "d": 1777,
    "y": 15839,
    "pts": [
      258,
      259,
      8076,
      8077,
      9777,
      9776
    ]
  },
  {
    "s": 43,
    "m": 7,
    "polynomial": "0x4021",
    "period": "5461",
    "e": 17,
    "d": 4317,
    "y": 5106,
    "pts": [
      10175,
      10174,
      12051,
      12050,
      6844,
      6845
    ]
  }
]
```
