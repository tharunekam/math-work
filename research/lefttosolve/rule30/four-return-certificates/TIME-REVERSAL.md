# A time-reversing conjugacy and an all-rank bound for white returns

Let S be Rule 30 in coordinates counted from its right-moving black boundary. Let F be the two-track map used to test the singleton orbit for agreement with its ring at the first wrap. **On each normalized finite prefix, F is conjugate to S run backwards in time.** The conjugacy works for every value of both tracks east of the anchor and commutes with restriction to a shorter prefix.

For r≥6, let C(r) count the terms strictly below r of the sequence 6, 70, 70+2^70, … with successor h+2^h. For every anchored initial pair, the first **1+r−ceil(C(r)/2)** columns of the first track have periods dividing 2^r. In particular, if that track starts white, all those sites are white at every multiple of 2^r. There are at least r such sites throughout 6≤r≤70+2^70. This gives a spatial lower bound on any test that excludes a white return and applies at every starting time. The temporal frequency of the genuine singleton center remains open.

## Coordinates and inverse

Write S(x)_0=1, S(x)_1=x_1 XOR 1 and S(x)_j=x_j XOR (x_(j−1) OR x_(j−2)) for j≥2. A track prefix of w sites, including its fixed anchor (0,1), corresponds to a normalized row on indices 0,…,2w−2. For i≥1 define Φ(x)_i by reading columns 2i−1 and 2i of the row S^(i−1)x. Set Φ(x)_0=(0,1). In the ordering A_1,B_1,A_2,B_2,…, each output bit equals its own initial bit XOR a function of the earlier bits. Hence Φ is a triangular bijection.

The identity F(Φ(Sx))=Φ(x) follows one site at a time. To reconstruct A_i, the difference between the two successive moving-row values is the OR of columns 2i−3 and 2i−2 at the earlier time i−1. For B_i it is the OR of the already reconstructed A_i and the western B_(i−1) at that time. The first A site uses the fixed black edge. Both finite updates are triangular permutations, so Φ(S^t x)=F^(−t)Φ(x) at every integer time. The inverse is explicit as well. To recover row bits 2i−1,2i from a pair p, read site i of F^(i−1)p. This follows by inserting p=Φ(x) in the time-reversal identity.

The attached program tested both directions on all 1,398,101 normalized finite states of track widths 1 through 11 and confirmed the image size separately at each width. The pure Lean file states both pointwise time-reversal identities. Its native status is recorded by the separate checking workflow.

## Improved Newton degree bound

Every normalized twelve-bit moving-row state returns to its initial value after 64 ticks. The attached independent checker replays all 2,048 states. This finite input also appears in our earlier moving-boundary analysis. [Earlier Lean source](https://github.com/tharunekam/math-work/blob/3ca9a7bda510642efd372ed1627bd422b32d6c39/research/math-fleet/workers/w383/temporal-dyadic/edges/record-frontier/UniformBase.lean)

A 64-periodic Boolean word has temporal Newton degree at most 63. The binomial basis through index 63 is triangular with ones on the diagonal on times 0 through 63, and all its basis functions are 64-periodic by Lucas's theorem. Thus the moving-row columns j≤11 have degree at most 63. The next column has degree at most 64 by the OR and summation recurrence. In the Boolean Newton basis, multiplying terms takes the bitwise OR of their indices and taking an exclusive sum raises the index by one.

Start the resulting degree envelope at D_11=63 and D_12=64, using D_(j+1)=1+max(a OR b) over a≤D_j and b≤D_(j−1). At H=2^r with predecessor H−d, the next value is 2H−d+1. If d>1 the following value is 2H and the new deficit is d−1. If d=1 the next value is already 2H and the deficit resets to H. Starting at exponent six with deficit one yields precisely the exceptional exponents counted by C. The index of the 2^r ceiling becomes j_r=2r−C(r). At every j<j_r the degree is less than 2^r and the column is 2^r-periodic. [Envelope calculation](https://github.com/tharunekam/math-work/blob/0cff7f4d8f2db734c80c2e7c0243c6ef3f948bf6/research/lefttosolve/rule30/four-return-certificates/UNIVERSAL-WIDTH.md)

The conjugacy sends the period of the moving-row column j=2i−1 to that of A_i, including under reversal of time. The eligible positive i satisfy i≤floor(j_r/2). Adding the anchor gives the claimed count. Run `node time-reversal.js` for the finite conjugacy checks and the entire finite base calculation.
