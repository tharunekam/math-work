# Every double-star diameter graph above the square-root-two ratio

Let d be the second-largest distinct distance of a finite set A of n≥5 planar sites and let Dd be the diameter. Suppose its nonisolated diameter graph is a double star with adjacent hubs U,V, with at least one outer leaf on each hub. If D>√2, then two distinct distances each occur on at most n unordered pairs. Scale d=1 below. A diameter path P–U–V–Q is induced, so the projection inequality gives D≤φ (see DiameterGoldenPhysical.lean). The equality case was proved by the pentagon threshold argument. We treat √2<D<φ.

## Upper clusters

Put U=(−R,0), V=(R,0), R=D/2. Every leaf at U has the form (p,f_D(p)), where f_D(s)=sqrt(D²−(R+s)²), and each leaf at V has the form (−q,f_D(q)), after an overall reflection. To verify the common sign, first subtract the squared distances to U,V and use the cross-leaf distances ≤1. This puts all abscissae p,q in [a,1−a] with a=(D−1/D)/2>.353. Each U leaf and each V leaf have p+q≤1. In particular p,q<.647. All absolute ordinates exceed .40: the envelope f_D(1−a) is smallest at D=√2, since f_D(s) increases in D and decreases in s, while a increases in D. There its square is 2−(1+1/(2√2))²>.16. Opposite signs between a U leaf and a V leaf would give squared distance above .8²+.706²>1. This proves the assertion simultaneously for both clusters. All leaf ordinates are at most 1 by the opposite hub disk.

Each cluster has diameter less than 1 by its horizontal spread <.294 and vertical spread <.60. Cross-cluster squared distance increases strictly in each abscissa. At a U leaf the derivative in p, divided by two, is

    q−R + (R+p) f_D(q)/f_D(p).

Here R−q≤1/(2D)<.354, R+p≥D−1/(2D)>1.06 and f_D(q)/f_D(p)>.40. The derivative is positive; the other coordinate has the same argument. Hence at most one cross-cluster pair can attain 1 (the largest abscissa in each cluster). A unit edge to the opposite hub requires exactly p=a or q=a, with at most one site each. Thus the number t of unit edges among the nonisolated diameter endpoints E is at most three.

## Four disks control all unit contacts to isolates

Write I=A∖E. Every I site lies in all unit disks centered at E. The hub disks give |x|≤1−R<.293 and y≤1/√2−|x|<.708−|x| by their upper supporting directions (±1,1)/√2. At each fixed abscissa in this strip, the upper boundary of every leaf disk exceeds .40+sqrt(1−.94²)>.708, so only its lower boundary can be relevant. For the U leaf with positive parameter p the lower boundary is

    f_D(p) − sqrt(1−(p−x)²).

It is strictly decreasing in p: its derivative has negative sign exactly when D(p−x)<R+p, by squaring positive sides using f_D(p)²=D²−(R+p)². This follows even at x=R−1, because R+p−D(p+1−R)=(D−1)(R−p)>0. Indeed p<.647<R. Reflect for the other leaf group. Consequently only the smallest-abscissa leaf of each cluster can have a unit contact in I. Together with U,V there are at most four relevant unit circles.

The diameter of I is strictly less than 1. Among any chosen cross-leaf pair, at least one abscissa s≤1/2, since p+q≤1. For w=|x| the decreasing lower-bound formula just proved gives

    y ≥ f_D(1/2)−k(w) > .736−k(w),    k(w)=sqrt(1−(1/2−w)²)≥sqrt(3/4)>.866.

The reflected sign of x only strengthens the bound, and f_sqrt(2)(1/2)>.736 follows by squaring. Take v,w to be the absolute abscissae of a higher and lower I site. Their squared distance is at most

    (v+w)²+(k(w)−.028−v)²
    ≤ w²+(k(w)−.028)²
    = .75+w+.028²−.056 k(w) < 1.

For the middle inequality subtract the two expressions; their difference is 2v(v+w+.028−k(w))≤0 since v,w<.293.

Let h be the number of I sites touching at least one of the four circles. The disk intersection is strictly convex: with at least two points, every open chord lies in the interior of every disk. Thus these h marked boundary sites are in strictly convex position. Their total unit incidences to the four centers are at most h+4. Indeed a defining circle contributes at most one connected arc to the intersection boundary: the other disks clip it in arcs of length <π and the common intersection of these minor arcs, within any one of them, is connected. An active arc meeting j≥1 marked points uses j−1 successive open gaps in their cyclic boundary order. Two distinct defining arcs cannot contain the same gap. The sum of j−1 over active disks is at most h; single-point arcs add zero to this sum. This also treats triple junctions. Cases h≤1 are immediate. No internal I unit edges exist. In a putative counterexample, m₁>n therefore gives

    n+1 ≤ t+h+4,     h≥n−t−3.

## A third distance missing from the marked set when t=3

In this case both clusters have a leaf at the minimum permitted parameter a. These two sites have equal ordinate y₀=sqrt(1−1/(4D²)) and belong to opposite clusters. Their horizontal separation 2a=D−1/D lies strictly between 1/√2 and 1, because √2<D<φ. It cannot occur in I.

Indeed, the two leaf disks imply for w=|x| that y≥y₀−sqrt(1−(a+w)²)≥w/3. To see this, at zero the right side is nonnegative since a≥1/(2D), and the derivative in w is at least a/sqrt(1−a²)≥1/√7>1/3. The hub disks still give y≤H−w and |x|≤W with H=1/√2, W=1−H. The resulting symmetric hexagon has vertices (0,0),(0,H),(±W,W/3),(±W,H−W). Its diameter equals H. Both axis vertices are that far apart. The distance from the upper axis vertex to a lower side vertex satisfies W²+(H−W/3)²≤H² since W/H=√2−1<3/5. From the lower axis vertex to an upper side vertex the same follows from W≤H. Between opposite upper/lower side vertices the square is 4W²+(H−4W/3)²≤H² since W/H<6/13; the two equal-height separations are 2W<H. The other pairs are no larger by the same horizontal/vertical ordering. Squared distance attains its maximum over a convex polygon at a pair of vertices. Hence diam(I)≤1/√2<2a.

## Counting classes on the convex marked sites

The diameter is rare and has at least three pairs. Supposing it is the only rare length, the total number J of distinct lengths satisfies J≤(n−1)/2 at odd n and J≤n/2−1 at even n by counting pairs at each other length. The h marked sites never exhibit D or 1. If t≤2, then h≥n−5 and J−2≤floor(h/2), in both parities. If t=3, then h≥n−6 and the additional absent distance 2a gives J−3≤floor(h/2), again in both parities.

For n≥17, Fishburn's convex minimum-distance classification (the W50 ConvexCircleCore result) now places at least h−1≥10 of the marked sites on one circle. All marked sites lie on the four identified unit circles. A distinct circle would meet them in at most eight sites, so the resulting circle is itself one of those unit circles. Its ≥h−1 sites are at mutual distance strictly below 1, hence lie in an arc of angular width less than π/3; this follows by choosing angular representatives about one site within ±π/3 and then comparing the two extremes. A pin at an arc end yields at least h−2 distinct distances among the marked sites alone. This exceeds floor(h/2) for h≥11. The lower orders through sixteen use the W50 published small-catalogue reduction. No unrestricted result is asserted here.

This is an ordinary proof. The root convex classification and the low-order catalogue are external mathematical inputs. There is currently no complete stock Lean receipt for this double-star deduction.
