# The primitive coefficient orbit of a three-mark chord

Let `0<a≤b≤c` be integers with gcd one. If

`(a+b+c)²−4(ab+ac+bc)=kabc`

for an integer `k`, then `(a,b,c)` lies in the orbit of `(1,1,k+4)` under coordinate permutations and the involution `(a,b,c) ↦ (a,b,2(a+b)+kab−c)`. At least two of `a,b,c` are **integer squares**. For a primitive curve `y²=(1+ax)(1+bx)(1+cx)`, both conclusions apply whenever a rational line meets three distinct positive integral abscissas, by the earlier chord theorem.

Take the largest coefficient `c`. When `a<b`, its other Vieta root `d` satisfies `cd=(b−a)²`, `0<d<b`. The jump preserves every common divisor because it is an integral involution in the last coordinate. It also preserves that coordinate's rational square class. Iteration strictly decreases the sum until the two smaller coefficients are equal. At `(a,a,c)`, cancellation gives `c=a(4+ka)`. Primitiveness forces `a=1` and then `c=k+4`. The two equal coordinates at that endpoint are squares. On the way back, an integer in the rational square class of 1 is an integer square by cancellation of a rational-square denominator. PrimitiveChords.lean formalizes the complete orbit and both actual square coefficients, using only the existing Vieta and square-cancellation lemmas.

For a distinct positive triple, reversing a strictly positive descent first exits the equal-coefficient endpoint through `(1,t,(t−1)²)` with `t=k+4≥3`. The cases `t=1,2` cannot reach a distinct positive triple along the strictly increasing reverse descent. This gives a concrete two-parameter search for the original six-input problem throughout all subsequent polynomial branches. A chord is an additional restriction on a six-input witness.
