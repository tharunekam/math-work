# Stepped local-palette rigidity, beyond the large-q separation

The previous same-group scalar identity has a second useful form:

    q(x-y)^2 + 4xy = (x+y)^2 + T^2(x-y)^2,  q=1+T^2.

In the scalar-root construction all same-group differences are multiples of S=Q^2, including the sign-paired groups. Write x-y=S k and u-v=S l for any two local mixed labels. Equality implies

    (x+y)^2-(u+v)^2 = T^2 S^2 (l^2-k^2).

With |x|,|y|,|u|,|v|<=M, the absolute difference on the left is at most 4M^2 (both squares lie in [0,4M^2]). Therefore if TS>2M, it vanishes, and k^2=l^2. Equal squared sums and differences again give equality of the unordered scalar pairs up to joint sign. This proof does not require q>8M^2. In the experimental families T is a multiple of 2Q^2, so the new sufficient condition can hold even when q is very small compared with M^2. The same exact attained local lower bound K >= m(3s^2+s)/4 applies whenever TS>2M. An attempted escape by merely reducing the buffer q while keeping all scalar-root step constraints must reach M>=TS/2. The primitive, radius and other-group statements still require their original conditions or explicit checks; this lemma alone only classifies same-group labels.

The small-buffer experiment reruns the full actual coordinate generation with T initially 2Q^2, increasing by 2Q^2 only as needed for unit tests. It records the comparison q<=8M^2 explicitly and verifies TS>2M. The complete palettes, actual witnesses, exact valuations, primitive gcd and expanded dot-product replay are rechecked. No root claim. The condition TS>2M is sufficient, not necessary.
