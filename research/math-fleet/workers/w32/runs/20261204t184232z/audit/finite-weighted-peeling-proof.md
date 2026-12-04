# Finite peeling proof of weighted palette transfer

Author: w32 / root. Date: 2026-12-04.
Status: complete ordinary mathematical proof, independently reviewed by pr_audit and claim_audit. Review: finite-weighted-peeling-review.md. Not yet Lean-verified. No novelty or Erdos661 root-solution claim.

This gives a wholly finite alternative to the earlier survival-function transport argument. The previous continuous proof remains valid; its analytic machinery is unnecessary for this finite statement.

## 1. Cardinality hypothesis and weighted cap theorem

Let X,Y,C be finite sets, Phi:X times Y->C any map, and M>=0 real. Assume that for every S subset X and T subset Y, with P=Phi(S times T),

  |S|*|T| <= M^2*|P|^2.                              (1)

Let w:X->R, v:Y->R and h:C->R be nonnegative functions such that

  sqrt(w(x)*v(y)) <= h(Phi(x,y))                      (2)

for every x,y. Write W=sum_x w(x) and V=sum_y v(y). Then

  sqrt(W*V) <= M*sum_c h(c),                          (3)

and equivalently

  W*V <= M^2*(sum_c h(c))^2.                         (4)

Only finite sums, positive minima, square roots and induction are required. A convenient Lean hypothesis replaces the actual image in (1) by any finite palette D covering all pairs from S times T. This is equivalent by image inclusion and cardinality monotonicity.

## 2. Balanced totals and induction parameter

First assume W=V=mu. We prove

  mu <= M*sum_c h(c)                                 (5)

by strong induction on

  |{x:w(x)>0}| + |{y:v(y)>0}|.

If either positive support is empty, its total is zero, so mu=0. The right side of (5) is nonnegative and the claim follows. Otherwise put

  S={x:w(x)>0}, T={y:v(y)>0}, n=|S|>0, m=|T|>0,
  a=min_(x in S) w(x)>0,
  b=min_(y in T) v(y)>0.

Both minima are attained because the supports are finite and nonempty.

Define the common mass to remove and the two cut levels by

  d=min(n*a,m*b)>0,
  s=d/n, r=d/m.

Then 0<s<=a and0<r<=b, and

  n*s=m*r=d.                                        (6)

Define residual weights

  w'(x)=w(x)-s if x in S, and0 otherwise,
  v'(y)=v(y)-r if y in T, and0 otherwise.

Equivalently w'=max(w-s,0) and v'=max(v-r,0), because s and r do not exceed the corresponding positive minima. Every residual weight is nonnegative. The exact new totals are

  sum w'=mu-d=sum v'.                                (7)

At least one minimum becomes zero: either d=n*a and s=a, or d=m*b and r=b. Each new positive support is a subset of the old one, and at least one inclusion is strict. Thus the induction parameter decreases.

## 3. Adjusting the caps

Let P=Phi(S times T) and delta=sqrt(s*r). For c in C define

  h'(c)=h(c)-delta if c in P, and h(c) otherwise.      (8)

For every c in P, choose an original pair x in S,y in T with Phi(x,y)=c. Since w(x)>=s and v(y)>=r, (2) gives h(c)>=sqrt(w(x)v(y))>=delta. Hence h' is nonnegative.

For any original positive pair, ordinary two-dimensional Cauchy-Schwarz gives

  sqrt((w(x)-s)*(v(y)-r)) + sqrt(s*r)
    <= sqrt(((w(x)-s)+s)*((v(y)-r)+r))
    =sqrt(w(x)*v(y)).                                (9)

All four square-root arguments are nonnegative. One can obtain (9) by applying Cauchy-Schwarz to the vectors

  (sqrt(w(x)-s),sqrt(s)),
  (sqrt(v(y)-r),sqrt(r)).

If both residual weights are positive, their pair lies in S times T, so (9) and (2) imply

  sqrt(w'(x)*v'(y)) <= h(Phi(x,y))-delta
                    =h'(Phi(x,y)).                  (10)

If either residual weight is zero, (10) follows directly from h'>=0. Thus the residual data satisfy the same cap hypothesis. The caps' total changes by exactly

  sum h'=sum h-|P|*delta.                            (11)

## 4. The cardinality hypothesis pays for the removed mass

By (1), n*m<=M^2*|P|^2. Multiplying by s*r>=0 and using (6) yields

  d^2=(n*s)*(m*r)
     <=M^2*|P|^2*s*r
     =(M*|P|*delta)^2.

Both sides before squaring are nonnegative, so

  d<=M*|P|*delta.                                    (12)

The induction hypothesis applies to (7)-(10):

  mu-d <= M*sum h'.

Adding (12) and then using (11) gives

  mu <= M*sum h' + M*|P|*delta =M*sum h.

This closes the balanced induction. No integration, limiting argument, density theorem, differentiability or inverse-function construction is involved.

## 5. Unequal totals without divisions in the recursive proof

If W*V=0, (3) follows from nonnegativity. Otherwise put mu=W*V>0 and define

  w_1(x)=V*w(x), v_1(y)=W*v(y),
  h_1(c)=sqrt(mu)*h(c).

Both weight totals are mu. Multiplicativity of square roots on nonnegative arguments and (2) give

  sqrt(w_1(x)*v_1(y))
    =sqrt(mu)*sqrt(w(x)*v(y))
    <=h_1(Phi(x,y)).

The balanced theorem yields

  mu<=M*sqrt(mu)*sum h.

Since sqrt(mu)>0, division by it proves (3). Squaring nonnegative sides proves (4).

For the older notation with nonnegative functions f,g and caps f(x)g(y)<=h(Phi(x,y)), take w=f^2 and v=g^2. The conclusion is the exact L2 weighted palette inequality with the same constant M as the set theorem.

## 6. Fully correlated tensorization

Suppose maps Phi_i:X_i times Y_i->C_i satisfy the cardinality theorem with nonnegative constants M_i, for i=1,2. Let A subset X_1 times X_2 and B subset Y_1 times Y_2 be arbitrary masks, and let D be their actual componentwise palette in C_1 times C_2.

For x in X_1,y in Y_1, let A_x,B_y be the second-coordinate fibers. For c in C_1, let D_c be the second-color fiber. If Phi_1(x,y)=c, the image Phi_2(A_x times B_y) lies in D_c, so the second factor theorem gives

  sqrt(|A_x|*|B_y|)<=M_2*|D_c|.

Apply (3) for the first map with weights w(x)=|A_x|,v(y)=|B_y| and cap h(c)=M_2*|D_c|. Exact fiber sums give

  sqrt(|A|*|B|)<=M_1*M_2*|D|.

This proves tensorization without any independence or Cartesian-product assumption on A,B,D. Iteration handles arbitrary finite products. CRT then transfers the already-proved prime-power product-palette theorem to every positive integer modulus.

## 7. Formalization status

The ordinary all-modulus theorem remains proved and reviewed. The complete prime-power Lean candidate is being checked separately. The new finite peeling argument has not yet been kernel-verified; it is the current formalization route for the weighted and CRT steps. The earlier layer-cake API audit and its standalone uncompiled candidate are retained as exploration records, not prerequisites of this proof.

Nothing here proves the real planar little-o construction in Erdos661.erdos_661. That exact root remains unresolved.
