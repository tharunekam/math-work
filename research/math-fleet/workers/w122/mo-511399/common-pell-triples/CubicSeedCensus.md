# The two cubic seed families and the remaining tree

For every positive base t of the alternating Pell enumeration, take a first step of either sign in n, then the smaller first step in |h|. This gives exactly
```text
n = 2t²±t+1,
q = 2tn+(2t±1),
h = nq−(2n²−1)t = 4t³±4t²+4t±1.
```
The two h polynomials are positive, odd, strictly increasing, and interlace: h₋(t)<h₊(t)<h₋(t+1). Their contributions through an arbitrary H can therefore be counted by two integer cube roots with a final comparison. A claimed coincidence with either polynomial needs only its positive base checked against floor(cuberoot(h/4)) and the next integer.

Every other complete reduced seed has starting base t with t⁵≤64H. Here are explicit bounds justifying the cutoff. For a reduced vertex h<n the smallest next h is nq−(2n²−1)h>n²/(2h), as proved in ReducedSeedTreeAndFibonacci.md. For a reduced vertex n<h the smallest next n is (2h²+1)n−hq>h²/(2n). Indeed after rationalization the numerator is n²+h²(4h²+3) and the denominator is at most (4h²+2h+1)n, which is at most 7h²n. Both directions of subsequent powers increase the new absolute coordinate on their ray.

If the first n-exponent has absolute value at least two, its n≥4t⁴, by the recurrence n₂=(4t²+2)n₁−1 and n₁≥t². Then its first new h already exceeds t⁵/64. If the first n-exponent is one and the h-exponent is one in the larger direction, the new h≥n²t≥t⁵. If the h-exponent has absolute value at least two, consecutive terms of its signed h-ray satisfy the recurrence of trace 4n²−2, with first absolute value greater than t. Thus its second absolute value exceeds 2n² times its first and exceeds t⁵/64.

Finally take the smaller first h, with first n≥t² and h>n²/(2t). A subsequent pair of steps gives n′>h²/(2n), h′>n′²/(2h), hence h′>h³/(8n²)>n⁴/(64t³)≥t⁵/64. No larger starting t can add a noncubic reduced seed. The verifier prunes an n-ray when its next smallest h exceeds H: for fixed t, the function n sqrt(4(t²+1)n²−(4t²+3))−(2n²−1)t is strictly increasing. If q is the square root in this expression, the derivative of nq is q+4(t²+1)n²/q>4tn.

The compressed census reproduced the entire 10^15 result, then finished H=10^24. Each cubic family contributes 62,996,052 distinct odd h. The remaining search has starting t≤144,955, visits 963,945 states and yields 158,568 noncubic pairs, including 116,376 odd h and 42,192 even h. All h in the noncubic set are distinct, and none overlaps either cubic family. Hence precisely 126,108,480 odd h≤10^24 and 42,192 even h have an additional reduced seed. At all other h in that interval the sole seed is zero. This is a complete count for the binary pair; a third coefficient still needs its own square test.
