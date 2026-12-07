# Signed geodesic second moments at every integral rank

Let N(W) be the number of distinct based, signed shortest word strings in exactly S,S^-1,T,T^-1 with integral product W. Put M_d=sum N(W)^2 over integral W of signed distance d. Matrices W and -W are distinct. The ordinary generating series has numerator and denominator coefficients (constant term first)

    P = [1,0,-2,42,-121,-18,2,-256,200,72,-80,32]
    Q = [1,-4,0,16,-35,48,-30,-12,24,-8].

In particular Q=(1-z)^3(1-z-6z^2+2z^3-12z^4+8z^6). Thus P/Q gives all original integral second moments, and the order-nine homogeneous recurrence applies for degrees at least 12. The individual-matrix routine also exports the projective shortest length and its own projective count. Those use the three projective letter strings s,t,t^-1.

## Derivation

For a positive determinant-one matrix with four nonzero entries use its unique alternating R,L run decomposition. In a fixed left orientation the pair of signed endpoint-polynomial values for P and PS, with rotation weight 2, has a shorter and longer entry (u,v), at lengths h and h+1. Upon switching run type and appending k>=1 letters, the minimum length becomes h+k+1. Its new ordered values are v and 2v+2u if k=1, or v and 2v if k>=2. This is the two-endpoint recurrence from 657e74e19658e9b5371c849c7823bfee50d91a3c.

Set t=z^2, s=z^2/(1-z). On first and second moments (u^2,uv,v^2) the transfer for appending one opposite run of arbitrary positive length is

    L = [[0,0,s],[0,2t,2s],[4t,8t,4s]].

The sum of one-run starts, including both possible first kinds and both left orientations, is

    F1 = 2 z/(1-z) (1,2,4) + 2 z^2/(1-z) (4,8,16) + 2 z^2 (0,4,20).

The final correction in F1 is the one-letter case with the initially longer orientation. Strictly positive matrices require at least two runs. Their sum is F=(I-L)^-1 L F1. For each such core, the two right orientations have distances h,h+1. Each projective word with a rotation gives equally many lifts to the two total central signs. Hence the two signed matrices together contribute half of the squared rotation-weighted word count at each right orientation, giving (F[1]+z F[3])/2, with vectors here numbered from 1.

Zero-entry matrices are counted separately. The four matrices I,-I,S,-S have signed counts 1,2,1,1. All other possibilities uniquely have the form +/-S^l T^k S^r with l,r in {0,1}, nonzero signed k. Write K=|k|. The pure positive translation has one spelling at K. Its central negative has 2(K+1) shortest spellings at K+2: the predecessor toward -T^(k-sign k) and the two signed rotation predecessors give the recurrence N_K=N_(K-1)+2, starting at N_0=2. With l+r=1, each signed target has one spelling at K+1. With l=r=1 it has two at K+2, except K=1 gives three. This follows either from the same one-run recurrence or from T S T=S T^-1 S projectively.

Thus the boundary series is 1+2z+4z^2 plus the following four contributions, each summed over K>=1:

    2 z^K,   2(2K+2)^2 z^(K+2),   8 z^(K+1),   4(2+1_(K=1))^2 z^(K+2).

Adding the interior and boundary series and clearing denominators yields P/Q above. The attached verifier performs exact polynomial cross-multiplication over the integers before any numerical comparison. Independently the direct four-letter integer BFS checks populations, numbers of literal shortest strings, and second moments at all radii through 16. The individual-word function was checked against every one of its 27,044 distinct signed matrices.

## First finite congruence fold

At a finite level of signed integral systole 2r, split each shortest nonidentity signed principal relator spelling in half. Its two radius-r endpoints (first half forward, second half reversed and inverted) are distinct integral matrices with the same signed finite image. Conversely every ordered pair of signed geodesic strings with that property gives one shortest relator. Strings representing the integral identity do not count as principal relators here. No cyclic rotation or inversion quotient is taken. The finite signed second moment is therefore the integral moment plus the number of shortest nonidentity integral principal relator strings. This handles a fiber with any number of integral endpoints.

| n | r | Integral signed second moment | Relator strings | Finite signed second moment |
| ---: | ---: | ---: | ---: | ---: |
| 2048 | 27 | 25039382832098 | 41250816 | 25039424082914 |
| 4096 | 29 | 240741305371506 | 16154624 | 240741321526130 |
| 8192 | 32 | 7174470314085666 | 211812352 | 7174470525898018 |

The same splitting argument works with a projective alphabet and its projective kernel if every term is defined projectively. The three numbers in this table use signed groups and signed word counts throughout.

Run `node geometry/integral-signed-word-moments.mjs`. For applications to other moduli import `integralSignedWordCounts` from `geometry/signed-integral-word-counts.mjs` with four exact safe-integer coordinates of determinant one. It returns a signed length h, a projective length projectiveHeight, and projective and signed word counts as BigInt.
