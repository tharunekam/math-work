# Odd palindromic returns and arithmetic reflection cosets in MO515077

Let S=(0,-1;1,0) and T=(1,1;0,1) be the original signed generators, using both inverse letters. A marked palindrome reads identically backwards as a sequence of letters. An odd cyclic palindrome admits a rotation to rev(w) j⁻¹ w for a single marked generator j. Its signed return is I and its projective return can also be −I. Ordinary odd returns may be shorter than these palindromes.

## Distance to a fixed coset

Conjugation θ by diag(1,−1) sends each generator to its inverse. Therefore the evaluation of rev(w) is θ(x)⁻¹ for x=eval(w). The palindrome evaluates to εI exactly when x=ε j θ(x). The isometry F_j(x)=jθ(x) exchanges 1 and j, and F_j²=1. A signed fixed point is equidistant from the endpoints of the marked edge. Conjugation by θ exchanges the inverse marking, preserving length and the sign ε, so only centers S,T are needed.

For odd n, the four families of solutions x, with free parameter u in (Z/n)× and v=(2u)⁻¹, are

| j | ε | x in row-major order | ordered column directions |
|---|---|---|---|
| S | + | (u,−v;u,v) | (+1,−1) |
| S | − | (u,v;−u,v) | (−1,+1) |
| T | + | (u,v;0,2v) | (∞,1/2) |
| T | − | (u,−v;2u,0) | (1/2,∞) |

These follow by equating four entries and imposing determinant one, which forces 2uv=1. For even n none of these equations has a solution, also seen by reduction modulo two and the parity character of the generators. For odd n every family has φ(n) elements, a single right coset of the diagonal determinant-one torus under column rescaling. Each ordered transverse pair of projective lines is realized by a determinant-one matrix because its determinant is a unit and can be rescaled to one. Its stabilizer at (∞,0) is precisely this torus. The left Schreier graph hence has |SL₂(Z/n)|/φ(n)=n²∏_{p|n}(1+1/p) vertices. The four distances in the table from (∞,0) are the respective shortest possible |w|. In particular the signed palindrome length equals 1+2 min(d_S+,d_T+) and the projective version uses the minimum of all four distances.

The swap of the two lines commutes with the action and moves the root to the adjacent S-root. Thus for each j the two distances differ by at most one. The signed and projective palindrome lengths differ by zero or two. Also h=TS satisfies h T θ(h)⁻¹=S, so left multiplication by h bijects the two fixed cosets of each given sign. The corresponding minimum lengths of w differ by at most two.

## Finite verification

The CSV gives all four Schreier distances at every odd level 3 through 1025. The signed and projective palindrome lengths coincide at 361 of the 512 levels and differ by two at the remaining 151. For each p-power q an element of the projective line is encoded as [r:1] or [1:pk], and Chinese remaindering gives the permutation of each line under S,T,T⁻¹. Breadth-first search on the ordered pairs uses only integer operations. Independently, a signed group Cayley search from the identity and all φ(n) actual fixed matrices recovers all 340 distances at levels 3 through 171 and directly multiplies the resulting 340 palindromic words. Witness digits 0,1,2,3 denote S,S⁻¹,T,T⁻¹. The word in each witness is w, with rev(w) j⁻¹ w giving the actual return.

The ordinary signed and projective odd systoles were previously certified equal, with the 250 values taken from the reconstructed, SHA256-checked member e06bcfae3eec2ec6981f0e21097632e920daf07a007f23c1f3878c4f36f88ce5 in the odd-girth directory at 784a77cb9ae22e2bb207627a84e0370b1c17f754. In increasing order of excess 0,2,4,6,8 over the ordinary odd systole, the signed counts are 86,82,50,26,6. The projective counts are 115,79,36,16,4. The first failures of palindromic attainment occur at n=31 on the signed group (29 vs 27) and n=33 projectively (33 vs 29). At n=345 even the shortest projective palindrome has length 53 versus the ordinary systole 45. This leaves the full sphere-unimodality statement open.
