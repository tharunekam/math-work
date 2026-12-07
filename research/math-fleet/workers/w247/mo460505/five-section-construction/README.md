# Five parallel sections in a residual Steiner design

Suppose a Steiner 2-(66,6,1) design has a distinguished point and a common cyclic group of order five cycling the other five points in each of its thirteen blocks. Write the 65 points as $(i,t)$, with $i$ a pencil group and $t$ in the field of five elements. A thirteen-point section meets every six-point block in zero, one, or three points. This note treats the case in which the section uses one point from every pencil group. Independent changes of origins make this section $t=0$. Its five translates partition the 65 points.

There are 130 blocks away from the distinguished point. Each meets six distinct pencil groups. Each of the five sections meets a block in zero, one, or three. The only possibilities are two triples, or one triple and three singletons. Within each section its 78 pairs give precisely 26 triples. The five sections therefore give exactly 130 triples in these 130 blocks. Every block has precisely one triple.

Developing by the cyclic group leaves 26 base blocks. The six-group supports form a 2-(13,6,5) design. In fact it is simple. On equal six-group supports the differences between corresponding positions would take six distinct values in a five-element field, since equal differences give a pair of points repeated after translation.

Normalize the repeated label to zero in each base block. Its three zero entries form a triple H. The 26 such triples form a Steiner triple system on the thirteen groups. Its remaining three entries T must be distinct nonzero field elements. For each pair of groups the five relative position differences must be exactly the five field elements. This is also sufficient. The [lifting code](model.mjs) constructs and independently checks the 143 six-point blocks and all five sections whenever a labeling exists.

## Restrictions on the missing label

Every base row misses one nonzero field element $m$. On the five-cycle of labels, regard two labels differing by one in either direction as neighbors. The row has five unordered neighboring position pairs when $m$ is 1 or 4, and seven when $m$ is 2 or 3. Every one of the 78 group pairs has two neighboring differences. Thus exactly thirteen base rows miss 1 or 4 and thirteen miss 2 or 3.

A further pointwise parity condition follows from fifth roots of unity. Let $N_{i,h}$ be zero when group $i$ misses block $h$ and equal to $\zeta^{t_{ih}}$ on an incidence. Every off-diagonal entry of $NN^*$ vanishes by the five differences. Its diagonal is 12. The sum of column $h$ is $2-\zeta^{m_h}$. For a fixed group let $a_t$ count its incidences at label $t$, and $b_t$ count its incidences with $t_{ih}-m_h=t$. Applying $NN^*$ to the all-ones vector gives $\sum_t(2a_t-b_t)\zeta^t=12$. The sole rational relation between the five roots is proportional to the all-ones relation. Summing the integer coefficients then gives $b_t=2a_t$ for every nonzero $t$, with $a_0=6$ and $b_0=0$. In particular, each group sees every shifted nonzero label an even number of times.

## Excluding a cyclic marked support on thirteen groups

Suppose additionally that a thirteen-cycle preserves the 26 supports together with their marked triples H. The marked Steiner system is the cyclic STS(13). Its two line orbits may be written as the translates of $\{0,1,4\}$ and $\{0,2,7\}$. For either triple there are 120 choices of the three other groups T. Across the two six-subsets each of the six undirected cyclic distances must occur five times. Precisely 32 of the 14,400 pairs survive. The [complete receipt](cyclic13.json) gives each pair of light triples separately.

For every surviving marked arrangement the code uses all 78 independent label variables, without imposing symmetry on the labels. The five differences at every group pair sum to zero, giving 78 homogeneous equations. Twenty-eight arrangements have zero-dimensional kernel. The other four have dimension one and fail the distinct-difference conditions. Thus a five-section construction of this kind cannot have a thirteen-cycle even on its marked support data.

Reproduce the cyclic calculation with `node cyclic13.mjs`. More general supports can be tested by importing `markedChoices` and `lift` from `model.mjs`. The former enumerates invariant marked triples for a supplied point permutation, and the latter checks arbitrary unsymmetrized field labels.

The [partition stabilizer](partition-stabilizer.md) is trivial, cyclic of order three, or cyclic of order five even without the common shift hypothesis. For the common-shift construction, the [complete marked-rigidity census](marked-rigidity.md) excludes every nontrivial permutation of the thirteen groups preserving the marked supports. Its 1,242,230 order-three cases use the published coarse-design catalogue.
