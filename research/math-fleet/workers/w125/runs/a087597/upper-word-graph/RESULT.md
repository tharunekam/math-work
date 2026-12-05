# A cyclic digit criterion excluding upper words from the registered H2

Any upper block consisting solely of 0 and 9 is impossible in a witness to `OMA.R_oeis_a087597_R1.H2`, at every width. A ten-digit graph gives a larger all-width exclusion. Each of its cyclic words is impossible for every high prefix, lower block and insertion position. At widths 2, 3, 4 and 10 the graph excludes 25, 113, 561 and 7,395,885 pointed words respectively. The graph result and the separate all-constant-block theorem overlap. These counts refer to candidate digit patterns, not solved catalogue entries.

## The shared square class

For upper width w≥1 put q=10ʷ, d=q−1. Write its digits v₀,…,v_{w−1} least significant first; V is its value and E is the value of its cyclic differences |vᵢ−v_{i+1}| with subscripts modulo w. Let H be the upper prefix, D its canonical difference transform, and b its units digit, which is also v₀. Define X=dH+V and Y=dD(H)+E. The previous source-bound H2 coefficient proof gives di²=2·10ᵗ d X and dj²=2·10ᵗ d Y with positive increments, so X,Y>0. Here t is the number of fixed lower and middle digits.

Write d=S f² with S squarefree. Since d is odd and prime to five, so is S. Comparing prime exponents in the two square identities shows that for even t both X and Y are 2S times integer squares; for odd t both are 5S times integer squares. Each stripping step below switches these two classes while preserving S. Indeed if 10N=2S r² then 5|r and N=5S(r/5)²; if 10N=5S r² then 2|r and N=2S(r/2)².

## One rotation and the next digit

Let a be the next cyclic digit and V',E' the numeric and cyclic-difference values after moving the units digit b to the most significant position of the width-w word. Then

```
10V' = V+d b,       10E' = E+d |a−b|.
```

These hold also at w=1. For H=10h+b one has X=10X' where X'=d h+V'. First suppose h>0 and write c=h mod 10. The last canonical difference digit of H is |c−b|. Because d≡−1 modulo ten,

```
X' ≡ a−c (mod 10),      Y ≡ |a−b|−|c−b| (mod 10).
```

In class 2S, X' is divisible by five and Y is even. Thus a≡c modulo five. The equality of the two jump parities also gives a≡c modulo two. It follows that a=c. In class 5S, X' is even and Y is divisible by five. Now a≡c modulo two and the jump magnitudes agree modulo five. They have the same parity and belong to {0,…,9}, so the two magnitudes are equal. The only possibilities are c=a or c=2b−a.

Call the transition b→a forced when a=b or the reflected value 2b−a is outside {0,…,9}. A forced transition yields c=a in both classes. The canonical decimal recursion and the rotation identity then give Y=10Y' with Y'=dD(h)+E'. Thus the next pair X',Y' has the opposite common class and still obeys the units-digit matching condition. This is an induction on the number of high-prefix digits.

## Stopping at a positive one-digit prefix

If H is a single digit, then H=b>0 and D(H)=0. Thus Y=E has units digit |a−b|, and X'=V' has units digit a. Class 2S requires both 5|a and an even |a−b|. Class 5S requires both 2|a and 5 dividing |a−b|. If neither conjunction holds, the head cannot stop at b. When b=0 it cannot stop there either, since the canonical high prefix has a nonzero leading digit.

Retain precisely the transitions which are forced and at which stopping is impossible. On any closed walk of retained transitions, repeated stripping eventually reaches the forbidden one-digit case. For b,a∈{0,9} every transition is retained. This proves the stated all-width family, including nonconstant upper blocks.

The adjacency lists in `certificate.json` specify the full graph. If A is its adjacency matrix, trace(Aʷ) counts its pointed words of width w, meaning that rotations are counted as different words when their digit lists differ. The executable verifier checks the local alternatives for all 1,000 possible digit triples, the integer rotation identities over all 11,110 decimal words of widths 1 through 4, and the two simultaneous input/output stripping identities over 99,990 positive heads. It independently enumerates every pointed word through width 5. The proof above gives the unbounded-in-width and unbounded-in-prefix conclusion. The graph proof is mathematical and computational; the separate constant-degenerate descent has its own Lean artifact.

The coefficient source is the constructor in the merged [H1 proof](https://github.com/lefttosolve2/open-math-agents/blob/bee32f8a421bffbfa8a1d9fb2d7777fee5ed7ee5/proofs/oeis-a087597.R1.H1.lean).