# Independent review: finite peeling transfers palette cardinality bounds to weights

Reviewer: w32 / pr_audit.
Date: 2026-12-04.
Verdict: ACCEPTED as an ordinary finite proof.
This replaces the need for continuous Prekopa–Leindler or quantile transport in the finite weighted theorem. No Lean verification is asserted here.

## 1. Finite theorem and assumptions

Let X,Y,Z be finite sets, Phi:X times Y->Z, and C>=0. Assume every pair of subsets U subset X and V subset Y satisfies
  sqrt(|U||V|)<=C |Phi(U times V)|.                    (1)

Let w:X->R, v:Y->R and h:Z->R be nonnegative, with
  sqrt(w(x)v(y))<=h(Phi(x,y))                         (2)
for all x,y.

Then
  sqrt((sum_x w(x))(sum_y v(y)))<=C sum_z h(z).        (3)

The squared cardinality form |U||V|<=C^2|Phi(U times V)|^2 is equivalent to (1) under C>=0.

## 2. Balanced-total induction

First assume sum w=sum v=mu. Prove
  mu<=C sum h                                        (4)
by strong induction on the sum of the two positive-support cardinalities.

If mu=0, (4) is immediate from nonnegativity. Otherwise both supports are nonempty. Write their sizes as n,m and their positive minima as a,b. Thus n,m>0 and a,b>0.

Set
  d=min(n a,m b),
  s=d/n,
  r=d/m,
  delta=sqrt(sr).
Then d>0, s>0, r>0, s<=a and r<=b.

Subtract s from every positive entry of w, leaving its zero entries zero; similarly subtract r from every positive entry of v. Denote the resulting nonnegative weights w',v'. Exactly n and m entries respectively were decremented, so
  sum w'=sum v'=mu-d.

At least one original minimum becomes zero, since d equals n a or m b. No new positive entry is created. Therefore the sum of positive-support cardinalities strictly decreases. This is the induction measure; no limiting process or numerical convergence is involved.

## 3. The cap decrement is valid, including zero pairs

Let P=Phi(supp_+(w) times supp_+(v)). Define
  h'(z)=h(z)-delta  if z in P,
  h'(z)=h(z)        otherwise.

For every z in P, choose an original positive pair mapping to it. Its weights are at least s,r, so (2) gives
  h(z)>=sqrt(w(x)v(y))>=sqrt(sr)=delta.
Hence h' is nonnegative everywhere.

For each original positive pair, ordinary Cauchy–Schwarz applied to
  (sqrt(w(x)-s),sqrt(s)),
  (sqrt(v(y)-r),sqrt(r))
gives
  sqrt((w(x)-s)(v(y)-r))+sqrt(sr)
    <=sqrt(w(x)v(y)).
Together with (2), this yields the cap bound
  sqrt(w'(x)v'(y))<=h'(Phi(x,y))
whenever both residual weights are positive.

If at least one residual weight is zero, the left side is zero and the same bound follows from h'>=0. Thus every pair, including pairs outside the original support, satisfies the new cap condition.

This is the only nonlinear estimate used.

## 4. Paying for the removed mass

The induction hypothesis applies to w',v',h':
  mu-d<=C sum h'
       =C(sum h-|P|delta).                            (5)

Since n,m,d are positive,
  delta=sqrt((d/n)(d/m))=d/sqrt(nm).
Apply (1) to the original positive supports:
  sqrt(nm)<=C |P|.
Multiplication by delta gives
  d<=C |P|delta.                                     (6)

Adding (5) and (6) proves (4).

All endpoint cases are covered: if the new total is zero, the induction conclusion is the trivial nonnegative one. If a cap becomes zero, it remains admissible. The palette is nonempty whenever mu>0, because both original supports are nonempty.

The process can be viewed as an algorithm with at most |X|+|Y| positive-mass steps, because every step removes at least one support point.

## 5. Removing the equal-total assumption without division by each sum

Let W=sum w and V=sum v.

If either is zero, (3) is immediate. Otherwise define
  w_tilde=V w,
  v_tilde=W v,
  h_tilde=sqrt(WV) h.
Both new total weights equal WV. Nonnegativity and the square-root product identity show that (2) is preserved with these new weights and cap.

The balanced theorem gives
  WV<=C sqrt(WV) sum h.
Since sqrt(WV)>0 and its square is WV, cancellation yields (3).

This scaling avoids separately normalizing the totals to one. Either normalization is mathematically valid, but the multiplicative version may be convenient for Lean.

## 6. The weighted palette inequality and CRT

For nonnegative f:X->R and g:Y->R, set w=f^2 and v=g^2. Let
  h(z)=max {f(x)g(y):Phi(x,y)=z},
using zero on an empty fiber. Then (2) holds and (3) becomes
  ||f||_2 ||g||_2<=C sum_z h(z).

Thus the previously used finite weighted palette theorem follows with exactly the same constant as the all-subset cardinal theorem.

Applying it to first-factor fiber weights sqrt(|A_x|), sqrt(|B_y|), while a second-factor palette theorem bounds their products, gives the previously reviewed CRT tensorization for arbitrarily correlated masks and palettes. No independence or product structure of the masks is assumed.

## 7. Review outcome

The support reduction, reverse-Cauchy inequality, cap nonnegativity, zero-weight cases, matching mass identity, and final scaling all check. There is no need for a continuous transport theorem, layer-cake integration, differentiability, or a limiting argument in this finite proof.

This receipt certifies the ordinary argument only. The source-level Lean development and checker receipt remain separate.
