# The saturated two-leaf diameter star, including five unit spokes

Use the notation and the hypotheses of two-leaf-third-distance.md and four-mixed-edges.md. The diameter star has center C and two leaves at distance D, where the second distance is 1 and D>√2. Assume m₁>n. Q consists of the q unit neighbors of C. The q−2 strictly intermediate sites on its circular arc form F. The convex diametral core K has c=n−q+1 vertices and c unit edges. At any shorter distance it contributes at most c pairs. Each radius less than 1 occurs at C at most twice. Write e for the third distinct distance, the greatest distance below 1. There are no e-pairs inside F. A mixed pair joins F to K. This note proves that when q≥5, either mₑ≤n or the entire configuration has at most ten sites. It therefore joins the finite small-n theorem and the independent small-q convex circle reduction.

## Locating the mixed pairs

Take C=(0,0). Write P₋,P₊ for the extremes of Q, of angles −θ,+θ with 0<θ≤π/6. Write a=cos θ. Every other Q angle lies strictly between them. Call the extremes of F H₋,H₊. All F distances to B=A∖{C} are at most e. As shown in four-mixed-edges.md, every mixed pair joins H₋ or H₊ to a unit neighbor of P₋ or P₊. Among nonleaves in K, there is at most one contribution from each endpoint P. A nonleaf adjacent to P₊ can contribute only with H₊, and one adjacent to P₋ only with H₋. At most two leaf contributions are possible, achieved only at opposite angular extremes of the two lists of leaf angles and hidden angles.

Put α=arccos(D/2), so α<π/4. The allowed leaf arguments form [−γ,γ], γ=α−θ>0: a radius-D site must be within unit distance of both P endpoints. In particular a leaf attached to P₊ must have argument −γ, and it is the lower of the two leaves; one attached to P₋ must have argument +γ and is the upper leaf. Each leaf has x coordinate at least D cos(α−θ)>a, since D cos α=D²/2>1. A nonleaf y touching P₊ has radius s≤1 and argument ξ≤θ−π/3≤−θ, as in four-mixed-edges.md. Consequently x(y)≤cos θ, with equality possible only for y=P₋ and θ=π/6. Reflect for the other endpoint. A unit edge on the strict left of the line x=a terminating at one P cannot coexist with a unit edge on the strict right terminating at the opposite P: the segments are disjoint. Any two diameter segments of a plane point set intersect, including at a shared endpoint.

If θ<π/6, a leaf contribution forbids the nonleaf contribution from the opposite P. Two leaf contributions use distinct leaves attached to opposite P endpoints, forbidding both nonleaf contributions. Therefore at most two mixed pairs occur, and mₑ≤c+4≤n for q≥5. We now assume θ=π/6. In particular P₋P₊ has length 1. Every nonleaf core vertex other than P₋,P₊ lies strictly to the left of x=a. Indeed the closed segment of the unit disk to the right of this line is the convex hull of the small unit-circle arc between the Ps. The whole open arc lies strictly in the triangle P₋P₊U for either leaf U: U is outside both endpoint tangents on their outward side, by U·P≥D²/2>1, and the two tangent half-lines bound the circular segment. No point of the cap except its endpoints can be a vertex of the convex core. On the line x=a itself, the segment between P₋ and P₊ likewise contains no other strict vertex.

## Three mixed pairs force four

Suppose at least three mixed pairs occur. If there are two leaf contributions, the two leaves have arguments −γ,+γ. Their farthest hidden partners are H₊,H₋, respectively. Equality of those distances implies that H₊ and H₋ have opposite arguments (both gaps are positive). The opposite unit edge on the right at each P forbids a strictly left nonleaf attached to it. The only possible nonleaf contributors are thus P₋ and P₊ themselves. Reflection exchanges their two potential hidden pairs, giving either zero or two of them.

It remains to consider one leaf contribution and two nonleaf contributions. Reflect if necessary, so the contributing leaf U has argument −γ and is unit to P₊; the other leaf V has angle λ∈(−γ,γ]. Only H₊ can meet U at e. Indeed, if U reached e with the lower H₋, either the upper leaf V or the upper hidden site would have larger separation, since the two positive-width lists have an extremal opposite-endpoint pair. Write t for the argument of H₊. In particular t>−γ. The right edge U P₊ forbids a strict-left nonleaf unit neighbor of P₋, so that endpoint's nonleaf contribution must be P₊H₋. Let Y denote the nonleaf unit neighbor of P₊ contributing with H₊. The points U and Y are distinct and each is at distance 1 from P₊ and at distance e from H₊, so they are reflections in the line P₊H₊.

Take the direction of P₊U to be −π/2+σ. Here 0<σ<π/2, because x(U)>a and its y coordinate is negative. The identity D²=2+2 sin(σ−θ), together with √2<D<√3 (the upper bound follows from γ>0), gives θ<σ<2θ. Set t₀=σ−θ. The direction of P₊H₊ is −π/2+(θ+t)/2, by the chord formula. Hence the direction of P₊Y is −π/2+t−t₀. If Y were strictly left, then t<t₀. Let T have argument t₀ on the C-unit circle. Reflection across P₊T interchanges U and P₋. Therefore

    |U−T| = |P₋−T| = 2 sin((θ+t₀)/2) = 2 sin(σ/2) = |U−P₋|.

The last equality measures the chord between the directions P₊P₋ and P₊U in the circle of radius 1 about P₊. Since −γ<t<t₀, strict angular monotonicity gives e=|U−H₊|<|U−P₋|. Also |U−P₋|<1 since −γ is distinct from +γ. This puts a distance strictly between e and 1.

Thus Y=P₋ and t=t₀. Both P endpoints contribute, so H₋ has argument −t₀ and e=|U−P₋|. For −γ<λ<γ, |V−P₊| is strictly between e and 1: on moving the leaf argument from −γ to +γ its distance to P₊ strictly decreases, since γ<θ. The endpoint values are 1 and |U−P₋|=e. Therefore λ=γ. Reflection now supplies the fourth mixed pair, as asserted.

## Four mixed pairs force a five-point core

The leaves are U₋=(u,−v), U₊=(u,+v) with u>a, v>0 and the hidden extremes have angles −t,+t. The unit edges include P₊U₋, P₋U₊ and P₋P₊. The mixed e-pairs include P₋H₊ and U₋H₊, hence U₋,P₋ are reflected across P₊H₊. The calculation above gives |U₋−P₋|=e, as well as |U₊−P₊|=e. Subtracting squared distances from U₋ to P₋ and P₊ (whose ordinates are −1/2,+1/2) gives e²=1−2v.

All other K sites lie strictly left of x=a. No edge between two of them can be unit since it misses the diameter P₋P₊. Neither P can have a left unit neighbor, because the opposite P has a right unit edge. Also U₋U₊ is disjoint from P₋P₊ and hence shorter than 1. The four marked sites therefore have exactly the three unit edges already listed. Every remaining core site must be attached to one or both leaves. If such a site Z=(x,y) touches U₋, then |Z−U₊|≤1 implies y≥0. The point P₊ on the same U₋-unit circle has x=a, y=1/2. Since x<a<u, the equation (u−x)²+(y+v)²=1 forces y<1/2. If 0<y<1/2, then

    e² = 1−2v < |Z−U₊|² = 1−4vy < 1,

which is forbidden. Thus y=0, and Z touches both leaves. The reflected argument treats a Z initially touching U₊. There is at most one such point left of x=a, since the intersection with y=0 on the circles' left branch is unique. The core has c unit edges on c vertices, whereas the four marked sites supply only three. The extra common neighbor therefore exists and c=5.

## Count

With at most two mixed pairs, mₑ≤c+4. With four, mₑ≤c+6 and c=5. Hence for q≥7 always mₑ≤n. If q=5 or 6 and the third distance is abundant, c=5 yields n=q+4, namely 9 or 10. All of these conclusions concern the two-leaf, abundant-second-distance case; applying them in an all-n theorem also uses the separate direct small-n and small-q results.
