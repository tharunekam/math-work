# Translation averaging of missing-difference localizers and the interval boundary

This is a direct calculation on actual Sidon sets. It identifies exactly which part of a class of affine-square localizers survives translation averaging and how that class relates to shift-difference counting.

## 1. An exact averaging identity

Let A be a Sidon subset of {0,...,n-1}, let k=|A|, and put

P_d = |{(a,b) in A^2 : b-a=d}|,    1<=d<n.

Every P_d is zero or one. Embed A in the cyclic group of order L>=2n-1. No negative ordinary difference aliases a positive d<n, so the cyclic difference counts at these labels are the same. Cyclic translations preserve them.

Choose arbitrary complex site profiles c_d on this group and weights u_d>=0. For a translate A+y define

ell_(d,y)=sum_(a in A)c_d(a+y).

A complex absolute square is the sum of two real squares, so these are sums of the real affine-square localizers considered previously. A constant term in a profile can be represented by a constant site weight divided by k when k>0.

Use the unnormalized Fourier transform hhat(xi)=sum_x h(x)exp(-2pi i xi x/L). Parseval gives the exact identity

(1/L)sum_y sum_d u_d(1-P_d)|ell_(d,y)|^2
 = (1/L^2)sum_xi |Ahat(xi)|^2
     sum_d u_d(1-P_d)|chat_d(xi)|^2.                        (1)

For each fixed frequency, the inner inequality is precisely weighted ordinary difference counting with nonnegative scalar weights u_d|chat_d(xi)|^2. Therefore the full translation average is a nonnegative combination of such scalar counting inequalities. This conclusion permits a different site profile for every d.

A common profile c, translated by any d-dependent offset, has |chat_d(xi)|=|chat(xi)|. In that case (1) factors into one missing-difference count sum_d u_d(1-P_d), multiplied by a nonnegative scalar. In particular this averaging cannot retain the phase-sensitive difference/local-wave correlation used by the explicit degree-six discriminator.

## 2. The exact standard shift certificate

For an integer h>=1 and x=0,...,n+h-2, let

B_h(x)=sum_(a in A)1_(0<=x-a<h).

The first two moments are

sum_x B_h(x)=kh,
sum_x B_h(x)^2=kh+2sum_(1<=d<h)(h-d)P_d,

where P_d=0 for labels outside the positive difference range. The second formula counts intersections of two translated length-h intervals.

Subtracting the squared mean gives the exact nonnegative decomposition

kh+h(h-1)-k^2h^2/(n+h-1)
 =sum_x [B_h(x)-kh/(n+h-1)]^2
  +2sum_(1<=d<h)(h-d)(1-P_d).                               (2)

The triangular missing-count term in (2) is the common-profile instance of (1), up to its scalar multiplier. Taking it together with the elementary variance inequality recovers the usual shift argument.

For example, k(k-1)/2<=n-1 gives k<=2sqrt(n). Choose h=ceil(n^(3/4)). Dropping the right side in (2) gives

k^2 <= (n+h-1)[1+(k-1)/h]
     <= n+O(n^(3/4)),

and hence k<=sqrt(n)+O(n^(1/4)). Both the boundary term h and the diagonal collision term nk/h are of order n^(3/4) in this calculation. Choosing another h without recovering some of the discarded right side does not improve the exponent.

For a scale check, set H=n^(1/4), h=sH^3+O(1), and k=H^2+cH+O(1), with fixed s>0 and bounded c. The left side of (2) is

s(1-2cs+s^2)H^5+O(H^4).

Thus a claim that the right side is merely nonnegative leaves a constant-order window for c. An improvement at this scale needs a quantitative uniform lower bound on the two explicit defect terms in (2), or a distinct inequality retaining further structure.

## 3. Exact form of the boundary terms

Let m(y)>=0 be a weight on the cyclic translation parameter. The unaveraged, weighted sum has the exact Fourier expansion

(1/L)sum_y m(y)sum_d u_d(1-P_d)|ell_(d,y)|^2
 = (1/L^3)sum_(xi,eta) mhat(eta-xi)
     Ahat(-xi) overline(Ahat(-eta))
     sum_d u_d(1-P_d) chat_d(xi) overline(chat_d(eta)).      (3)

With the Fourier convention above the signs come directly from
ell_(d,y)=L^-1 sum_xi chat_d(xi) Ahat(-xi) exp(2pi i xi y/L).

When m is constant, all off-diagonal terms vanish and (3) is exactly (1). For an interval-restricted translation average, the terms with xi!=eta are the only source of information beyond the scalar reduction in (1). Their phases depend on A, the window, and the chosen difference-dependent profiles. Replacing them by a translation-invariant squared-norm estimate discards precisely this information.

There is a second elementary collapse for monotone endpoint-count profiles. For example U(d)=|A intersect [0,d)| gives

sum_d (1-P_d) U(d)^2
 =sum_(a,b in A) sum_(d>max(a,b))(1-P_d).

Thus this unaveraged prefix-square localizer is a positive combination of ordinary tail difference counts. To use both endpoints one must retain their signed cross term or establish additional estimates on the tail deficits.

These identities identify a specific remaining direct problem: obtain a quantitative bound from the off-diagonal contributions in (3), or from correlated finite-interval endpoint deficits, which survives comparison with (2). The calculation does not provide that bound.

## 4. Degree convention for the preceding discriminator

The degree-six obstruction in missing-difference-localizer-obstruction.md concerns the Boolean/Sidon equality encoding with every monomial multiplier permitted up to total degree six. Expanding P_d^2-P_d expresses it in Boolean site and forbidden-collision generators through degree four. Multiplying by ell^2 then uses their degree-six multiples. Positive degree-six squares together with these equality multiples force L[(1-P_d)ell^2]>=0.

A larger positive matrix that only retains the earlier scalar forbidden moments without enforcing the corresponding higher-degree equality multiples is a different system. In an encoding that directly includes P_d<=1 and its affine-square localizers, the same inequality is imposed at degree four.

The results above are ordinary finite identities on actual Sidon sets. They do not give the Erdős 30 asymptotic upper bound.
