# Optimal mixing weights for the nine archived donors

Among convex combinations of the [nine recorded sets](h4383-rational-mixture.md) satisfying the finite bounds through row 4382, the minimum support size is seven. The least common denominator of rational weights is twelve, attained by a unique weight vector:
$$
(a,b,c,d,e,f,g,h,i)=(2,1,0,1,2,1,1,4,0)/12.
$$
It leaves 91 nonbinary memberships. The first varying coordinate is 3760.

## Necessary inequalities

Use nonnegative weights in the original donor order, before or after a common positive rescaling. These conditions follow directly from counting the ordered pairs in the indicated row of each donor.

| Row | Required inequality |
|---:|---|
| 3933 | $f\le g$ |
| 4025 | $i\le c+f$ |
| 4029 | $c\le g$ |
| 4071 | $e\le b+c+f$ |
| 4115 | $g\le d$ |
| 4157 | $a\le f+g$ |
| 4164 | $i\le h$ |
| 4246 | $b\le g$ |
| 4282 | $c\le b$ |
| 4352 | $h\le b+c+2d+e+2f$ |
| 4377 | $4d\le a+e$ |
| 4382 | $a+3b+3c+3d\le2h+i$ |

If $g=0$, these inequalities force $b=c=f=e=a=d=i=0$ and then $h=0$. Thus $g>0$. Now $d\ge g$, $a\le2g$ and $a+e\ge4g$ imply $e\ge2g$. Conversely $e\le b+c+f\le3g$, so $a\ge g$. Since $e\le 2b+g$, one has $b\ge g/2$. Combining $4g\le a+e\le(f+g)+(2g+f)$ gives $f\ge g/2$. The last row and $i\le h$ give $h>0$. All seven coordinates $a,b,d,e,f,g,h$ must be positive.

## Minimum number of fractional memberships

At every coordinate where two of the seven compulsory donors disagree, the normalized membership lies strictly between zero and one. One donor with positive weight contributes to membership and another with positive weight contributes to its complement. The union of the seven supports minus their intersection contains exactly 91 coordinates, from 3760 to 4379. Thus every feasible mixture of these nine donors, including mixtures with real weights, has at least 91 fractional memberships. The denominator-twelve solution puts all its weight on those seven donors, so it attains equality.

## Minimum integer mass

Clear denominators. If $g\ge2$, summing the established bounds gives $a+b+d+e+f+g\ge6g\ge12$, with $h>0$ in addition. If $g=1$, the positive integers $b,f$ both equal one and $c$ is zero or one. Since $4d\le a+e\le5$, also $d=1$.

When $c=0$, one has $e\le2$ and $a\le2$. Their sum is at least four, hence $a=e=2$. The seven coordinates other than $h,i$ sum to eight. The final row requires $2h+i\ge8$, forcing $h+i\ge4$, with equality only for $h=4,i=0$. When $c=1$, the seven coordinates other than $h,i$ sum to at least nine, while $2h+i\ge a+9\ge10$. Their total is then at least fourteen.

## Feasibility and replay

The [denominator-twelve data](../search/relaxations/horizon-4383-mixture-12.json) attain both minima. Direct integer enumeration checks all 4,319 prescribed rows. Exactly 331 lower and 255 upper bounds are tight. Since all variable coordinates are at least 3760, a checked sum has at most one variable operand. Consequently the convolution of the averaged membership is the weighted average of the original row counts. A carry-free integer square independently verified this equality on all 4,383 coefficients.

Run the existing checker from the search directory:

~~~sh
python3 verify_rational_mixture.py intermediate/horizon-4382.json relaxations/horizon-4383-mixture-12.json
~~~

These minima concern the nine specified donors. The search for a Boolean witness through row 4382 remains open.
