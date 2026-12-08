# Combined closure: arbitrary exact Ramsey strips AND full additive and multiplicative composition bounds

This strengthens both README.md and Lexicographic.md in the same independent research scope. For EVERY fixed integer M>=2, a single oscillating integer array now preserves all their claimed properties simultaneously, including the precise near-diagonal factor-2 bound. No actual Ramsey root solution is claimed.

## Theorem

There is a symmetric coordinatewise nondecreasing integer array U(k,l), k,l>=1, such that:

* U(k,l)=R(k,l) if min(k,l)<=M (two entire infinite strips of the true Ramsey array).
* (k-1)(l-1)+1<=U(k,l)<=binom(k+l-2,k-1).
* U(k,l)<=U(k-1,l)+U(k,l-1) when k,l>=2.
* U(k1+k2-1,l)>=U(k1,l)+U(k2,l)-1 and its transpose for all positive arguments.
* With W(x,y)=U(x+1,y+1)-1, W(ac,bd)>=W(a,b)W(c,d) for all nonnegative arguments. This is the full shifted lexicographic-product inequality, not just a balanced special case.
* For every integer 0<=s(n)=o(n), eventually U(n,n)<=2^s(n) U(n-s(n),n), also transposed.
* liminf U(n,n)^(1/n)=(7/4)^(2/3) and limsup U(n,n)^(1/n)=(7/4)^(5/6).

The proof is an abstract closure construction and a uniform loss estimate. It does not use or claim the convergence of the actual Ramsey numbers.

## Base array and a dominating envelope

Let A(x,y)=R(x+1,y+1)-1, with zero axes. Both additive join inequalities and the multiplicative lexicographic inequality for A follow from the actual finite graph constructions explained in README.md and Lexicographic.md. A also has the shifted Pascal upper inequality A(x,y)<=A(x-1,y)+A(x,y-1)+1, x,y>=1.

Use the same explicit integer function f as README.md, with consecutive increments 0 or 1 and bounds (2/3)t-2<=f(t)<=(5/6)t. Its exact normalized endpoints are 2/3 and 5/6. Write c=7/4, L=max(6,M-2), D=M-1, and

    g(m)=f(max(1,m-L)),  E(m)=ceil(c^g(m))-1,
    V(x,y)=max(x*y,A(min(x,M-1),y),A(x,min(y,M-1)),E(min(x,y))).

The base V has zero axes, exact true Ramsey strips and the shifted Pascal upper inequality, by the same argument as README.md: E stays unchanged along one predecessor off the diagonal; on the diagonal ceil(c^g(m))<=2ceil(c^g(m-1)). The strip equality uses g(m)=0 for m<=M-1.

For positive m,p, g(mp)>=g(m)+g(p). When either <=L+1 its g is zero, so monotonicity suffices. Otherwise m,p>=L+2>=8, and mp>=2(m+p). The lower bound (2/3)(mp-L)-2 is at least the upper bound (5/6)(m+p-2L) on the sum.

Introduce the nonnegative real envelope

    H(x,y)=(xy)^D c^g(min(x,y)).

It is separately superadditive: (a+b)^D>=a^D+b^D for integer D>=1, and the exponential factor is monotone. It is also multiplicatively superadditive in the sense H(ac,bd)>=H(a,b)H(c,d), since min(ac,bd)>=min(a,b)min(c,d) and g has the just-proved product inequality. On the axes it is zero. We have V<=H: E<=c^g, xy<=(xy)^D for x,y>=1, and the clamped Ramsey terms are <=(xy)^D. For the last claim, if x,y>=2 use binom(min(x,M-1)+y,min(x,M-1))<=(x+y)^(M-1)<=(xy)^(M-1); the transpose is identical. If x=1 or y=1, exact R(2,l)=l gives V=xy.

## Closure under all three finite compositions

Define W=0 on the axes. For x,y>=1, recursively on x+y take the maximum of:

1. V(x,y);
2. W(a,y)+W(b,y) over a,b>=1 with a+b=x;
3. W(x,a)+W(x,b) over a,b>=1 with a+b=y;
4. W(a,b)W(c,d) over a,b,c,d>=1 with ac=x, bd=y, excluding either factor rectangle equal to (1,1).

Every child has a strictly smaller sum of dimensions, so the finite maximum is well-defined. W(1,1)=1 handles the excluded trivial product cases; axes handle zero cases. Thus W has the desired additive and multiplicative lower inequalities, monotonicity and symmetry. Because all base and composite terms are dominated by H, induction gives V<=W<=H everywhere. On the prescribed strips, each child remains on the strip. A dominates every candidate there by its genuine graph-composition inequalities, and V=A there. Hence W=A exactly.

## New key lemma: Pascal survives the product closure

The additive split cases are proved in README.md by applying the child Pascal inequality to only one child. The base case follows from V<=W. For a maximizing product W(x,y)=W(a,b)W(c,d), where x=ac, y=bd, both factors are smaller rectangles and so satisfy the induction hypothesis for Pascal. The two lower-composition inequalities give

    W(x-1,y) >= W(a(c-1),bd)+W(a-1,bd)
              >= W(a,b) W(c-1,d)+W(a-1,b),
    W(x,y-1) >= W(ac,b(d-1))+W(ac,b-1)
              >= W(a,b) W(c,d-1)+W(a,b-1).

The identities ac-1=a(c-1)+(a-1) and bd-1=b(d-1)+(b-1) remain true when a or c, or b or d, equals 1. All zero cases are covered by the exact axis identities. The inequalities use additive lower bounds, product lower bounds and monotonicity. Sum both lines and add 1. By Pascal for the first factor, W(a-1,b)+W(a,b-1)+1>=W(a,b). The resulting lower bound is therefore at least

    W(a,b)[W(c-1,d)+W(c,d-1)+1] >= W(a,b)W(c,d).

The last step is Pascal for the second factor. This closes the induction with exactly one +1, not a product-dependent error. Consequently U=1+W has the classical Pascal upper inequality and the classical binomial upper bound.

## Oscillation and exact near-diagonal rate after product closure

The lower bound W(n-1,n-1)>=ceil(c^g(n-1))-1 and the upper bound W(n-1,n-1)<=(n-1)^(2D)c^g(n-1) differ only by a polynomial factor for positive sufficiently large n. Taking normalized logarithms proves the stated exact endpoints, since the shift L is fixed and f has increments at most one.

To preserve the exact decrement estimate, fix x,y<=n with x-1,y>=3n/4. Take an optimal recursive expression for W(x,y), flatten its outer additive cuts, and regard each base leaf or product node as a positive rectangular leaf in a guillotine tiling. A product leaf retains its full product subexpression. Delete the leftmost unit column. At most y<=n leaves are affected, and restricting the outer additive cuts yields a legitimate tiling of the smaller rectangle. Unaffected leaves retain their entire values.

For any affected base leaf of size a-by-b, either its value is bounded by n^(2D)+O(1) (clamped terms, product xy, bounded exponent) or its new weight after deletion is at least 1/q times its old weight, with q=19/10. The latter is the same ceiling-ratio argument as README.md: t falls by at most one, and if the preceding exponent is at least five, c*c^5/(c^5-1)<q. Width one leaves never belong to the large-exponential case.

For an affected product leaf, the original product value is exponentially smaller than the whole near-diagonal rectangle. Indeed suppose the leaf has side lengths A0=ac, B0=bd, both <=n, with both factor rectangles nontrivial. Put m=min(a,b), p=min(c,d). The nontriviality of (c,d) implies m<=n/2, since c>=2 or d>=2. Symmetrically p<=n/2. Also mp<=min(A0,B0)<=n, so at least one of m,p is <=sqrt(n). Thus m+p<=n/2+sqrt(n). The envelope gives the following uniform bound on the product leaf:

    W(a,b)W(c,d)
      <= (A0 B0)^D c^(g(m)+g(p))
      <= n^(2D) c^((5/6)(n/2+sqrt(n))).

This uses g(t)<=5t/6, valid for every positive t. Replace such a leaf by any legitimate smaller-rectangle expression when its new width is positive, or discard it if the width is zero. We need no lower estimate on its replacement value. Counting all affected leaves and applying maximality of W on the smaller rectangle gives the uniform inequality

    W(x,y)<=q W(x-1,y)+O_M(n^(2D+1)c^((5/6)(n/2+sqrt(n)))).

In contrast W(x-1,y)>=E(min(x-1,y))>=c^(n/2-O_M(1))-1. The error divided by this lower bound tends to zero, since the exponent gap is n/12-(5/6)sqrt(n)-O_M(1). Hence W(x,y)+1<=2(W(x-1,y)+1) for all sufficiently large n uniformly in this comparable range. For any s(n)=o(n), iterate at y=n-1 from x=n-1 to x=n-s(n)-1, which lies entirely in the range eventually. Transposition completes the claim. This proves the precise factor-2 inequality even for s=1.

## Scope and replay

The combined model simultaneously preserves every finite or asymptotic property listed in the theorem. It does NOT preserve the full W16 coupled-moment inequality (not established), every known refined off-diagonal upper bound, or realization by actual extremal graphs. It is a limitation of arithmetic/compositional approaches, not a disproof of Erdős 77. New progress toward the true parent must exploit constraints beyond these simultaneous inequalities. The product-case Pascal preservation argument is particularly useful as a general closure lemma.

The companion check_both.py implements the exact max recursion with integer arithmetic and a binomial Pascal surrogate for A. It checks the closure properties for three strip widths, including all factor pairs and exact envelopes. It does not assert that the surrogate is the actual Ramsey array. The proof above is written mathematics; the new product-case induction is not yet kernel verified.
