# How many points can several centers match?

Fix disjoint planes $P,R$ and let $s_z$ count the pairs $(a,b)$ in $P\times R$ with third point $z$. The weights on the two planes are zero and the weights on the 107 exterior points sum to 169.

**Any two distinct exterior centers have combined weight at most 17.** If their joining line meets either plane, the upper bound is 15. Moreover, the sum on every line disjoint from both planes is at most 21. The triangle flags counted in the companion note occur on at least **1,178 different unordered pairs of disjoint planes**.

## Two-center inequality

Let $K$ be the line of the two centers $z,w$. First suppose it is disjoint from both planes. The 13 planes on $K$ partition each of $P,R$ into sections of sizes 0, 1 or 3. In a particular plane let $a,b$ be those two sizes. Each product using a center on $K$ has both endpoints in the same section plane. For sections of size 3 and 3, the nine entries in the local midpoint table have profiles A, B or C. The two largest entries sum to at most four. For sections of sizes 1 and 3, each center can match the singleton at most once. For two singletons, their unique product supplies at most one match in total. Zero sections contribute none. In all cases the contribution of $z,w$ is at most $2(a+b)/3$. Summing and using integrality gives $s_z+s_w\le\lfloor52/3\rfloor=17$.

If $K$ meets $P$ in $c$, it avoids $R$ and $zw=c$. The point $c$ cannot contribute to either score: $zc=w$ and $wc=z$ lie outside $R$. Among the planes on $K$, exactly six cut $P$ in a line through $c$, and these alone can contribute. In such a plane with a three-point section of $R$, the two local lines are disjoint and the third point of the two centers lies on one of these lines. The exhaustive local tables give maximum combined score three in this case. For a one-point section of $R$ the maximum is two. Let $u,v$ count, among the six planes, the sections of $R$ of sizes three and one. Then $u+v\le6$ and $3u+v\le13$. On these nonnegative integers $3u+2v\le15$. Interchanging $P,R$ covers the other possible crossing.

The local check traverses each unordered pair of disjoint lines in each STS(13) and each unordered pair among the remaining seven points. It classifies their combined score according to whether their third point is on a chosen line. The counts of score 1, 2 and 3 in the crossing case are respectively (156, 936, 468) and (216, 936, 408) for the cyclic and noncyclic systems. There are no higher crossing scores.

## Three collinear centers

Take a line $K$ disjoint from both planes and sum the scores of its three points. In a plane on $K$ with section sizes 3 and 3, this is the number of local lines transversal to three specified, mutually disjoint lines. The exhaustive local counts give four or five transversals. The counts, with a distinguished unordered pair and third line, are (156, 234) in the cyclic model and (96, 294) in the noncyclic model. For a 1-by-3 section the score is at most three, and for a 1-by-1 section it is at most one. For any nonempty union of sections, including a single nonempty side, the score is consequently at most $a+b-1$. At least five planes are occupied since they each contain at most three points of $P$. Summing gives $26-5=21$.

## Distribution of the reflected triangles

For an $s$-subset of either STS(13), the minimum number of complete lines for $s=0,\ldots,13$ is

`0, 0, 0, 0, 0, 0, 0, 1, 4, 7, 10, 15, 20, 26.`

The verifier checks all 8,192 subsets of each design. Subtract these numbers from the corresponding binomial coefficients $\binom{s}{3}$ to obtain upper bounds $f(s)$ for the number of noncollinear triples at a center of weight $s$.

Let $t$ be the largest weight. It is at least two since 169 exceeds 107. All remaining weights are at most $h=\min(t,17-t)$, and their sum is $169-t$. For each fixed $h$ use $F_h(0)=0$ and

`F_h(n) = max over 1 ≤ k ≤ min(h,n) of f(k) + F_h(n-k).`

This allows arbitrarily many remaining centers and therefore supplies an upper bound. The maximum of $f(t)+F_h(169-t)$ is **1,117**, reached by the relaxed weights 9 and twenty 8s. Consequently an unordered plane pair accounts for at most 2,234 ordered triangle flags. The lower bound of 2,629,500 flags gives at least 1,178 different unordered plane pairs. The relaxation makes no assertion that the maximizing weights can occur on an actual pair.

[Main flag count](README.md) · [Reproducer](verify.cjs) · [Complete numeric output](receipt.json)
