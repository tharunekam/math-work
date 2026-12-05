# Prescribed leading and trailing differences of genuine triangular inputs

Let T(n)=n(n+1)/2 and D be the canonical decimal adjacent-absolute-difference map.
Take an N-digit positive integer y. Suppose its first h and last l digits all belong
to {0,1,2,3,4,5}, with h,l≥1 and N≥2(h+l)+4. There exists an (N+1)-digit triangular
integer m such that D(m) has N digits and agrees with y at its first h and last l
places. The interior digits of y are unrestricted. The source constructs a particular n
with m=T(n) using exact integer arithmetic.

**Suffix.** Starting with input units digit 0, read the l desired differences backwards.
From any digit x, one of x and 9−x is at least 5, so each specified absolute difference
has a legal next digit. This gives l+1 prescribed low digits of m, ending in 0.
To impose them on a triangular input start with n=0 mod 20, so T(n)=0 mod 10.
Once the i low digits are fixed, put P=10^i and change n to n+2tP. The triangular
number changes by tP(2n+1)+2t²P². Since n remains 0 modulo 20 and i≥1, the
next digit changes by t modulo 10. Select t in {0,...,9} to enforce the next digit.
After l lifts the constructed index r, and indeed every nonnegative index congruent
to r modulo M=2·10^(l+1), gives the requested suffix of m.

**Prefix.** Start at input digit 5 and traverse the h high differences in left-to-right
order using the same digit-walk rule. Let P be the resulting (h+1)-digit prefix and put
L=N+1. The admissible inputs form the half-open interval [A,U) with
A=P·10^(L-h-1), U=(P+1)·10^(L-h-1). Since the first digit is 5, U≤6·10^(L-1).
On this interval the inverse to T on the positive real axis is
f(x)=(sqrt(8x+1)−1)/2, with f'(x)=2/sqrt(8x+1)≥(2/7)·10^(-(L-1)/2).
The interval [f(A),f(U)) therefore has length at least
(2/7)·10^(N/2-h)≥(200/7)·10^l>M. It contains an integer n in the prescribed
class modulo M. Its triangular number has both requested ends. Since the leading
difference is the first digit of y, which is nonzero, D(m) has exactly N digits.

**Application to triangular targets.** For k≥4 take j=2(10^k−1)/3. Direct
expansion gives T(j)=(2·10^(2k)−10^k−1)/9, the word consisting of k twos followed
by k ones. For every h,l≥1 with h+l≤k−2, the construction gives an actual triangular
input of length 2k+1 with D(m) and T(j) equal in those h+l high and low places.
In particular, k−2 of the 2k digits can be prescribed at the two ends for every k.
Both the input and the comparison target are triangular over the integers. This
argument leaves their middle digits free. The companion program checks full equality
separately. The examples in the receipt have different middle digits.

Prior W53 work identified the twos-and-ones output and performed exact index lifting
for bounded k. This statement combines its triangular-index lift with a leading-digit
interval large enough to meet a prescribed residue class, for every admissible size.
It does not infer an unbounded sequence of complete matches.
