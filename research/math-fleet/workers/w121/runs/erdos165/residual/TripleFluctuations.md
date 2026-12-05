# Fluctuations forced by triangle-freeness

Let u,v be distinct nonadjacent vertices of a finite simple triangle-free graph. Write C=N(u)∩N(v) and let R be the possible independent extensions outside {u,v}. For w in R put t_w=|C∩N(w)|. There are two exact identities.

    Σ_{w∈R} t_w = Σ_{x∈C} (deg(x)−2).
    Σ_{w∈R} choose(t_w,2) = Σ_{{x,y}⊂C} (codeg(x,y)−2).

Every neighbor of a witness x in C other than u or v is nonadjacent to both u and v, since either adjacency would form a triangle with x. Counting (w,x) gives the first identity. For distinct x,y in C the same observation shows that each common neighbor of x,y except u,v belongs to R. Count (w,{x,y}) for the second. TripleCodegree.lean proves the first identity for every finite graph under the stated symmetry and triangle-free conditions. Both identities are checked separately on all labelled triangle-free graphs through order seven and on the Petersen and Clebsch graphs.

## The regular model

Suppose G is d-regular on n vertices and every distinct nonadjacent pair has the same positive codegree c. Write b=n−2−2d+c. For a uniform w in R of any nonedge, the first two factorial moments are fixed by (n,d,c):

    E t = c(d−2)/b,
    E[t(t−1)] = c(c−1)(c−2)/b.

The second formula also holds for c=1 and c=2. For c>1 the distinct witnesses x,y in C are nonadjacent, giving codeg(x,y)=c. The size of the residual after {u,v,w} is exactly n−3−3d+3c−t_w by inclusion–exclusion. In particular constancy of the independent-triple residual sizes forces b to divide c(d−2). If 0<c(d−2)<b, constancy is impossible.

Let τ=c(d−2)/b. The variance of the triple residual, conditional on this pair, is exactly

    τ(1−τ)+c(c−1)(c−2)/b.

Consequently Pr(t≥2)≤c(c−1)(c−2)/(2b) and τ−c(c−1)(c−2)/b≤Pr(t=1)≤τ. This describes the size of the fluctuation as well as its existence. In the Ramsey-scale parameter range d→∞, n of order d²/log d and c of order log d, one has τ of order (log d)²/d, and Pr(t=1) is asymptotic to τ. The variance itself tends to zero. This rules out an exactly homogeneous higher-order model and gives a concrete limitation of using its forced level-three variance to recover the upper coefficient.

Petersen has (n,d,c)=(10,3,1), and within each eligible three-vertex extension list the t-values are 0,0,1. Clebsch has (16,5,2) and t is exactly 1 on all six choices. The calculations are conditional model restrictions and do not establish the existence of large regular graphs with these parameters.

## Edge drift across levels

With the notation of ExtensionMoments.md, for each residual graph H of order r and twice-edge count h, triangle-freeness gives

    Σ_{x∈H} 2|E(H−N_H[x])| = r h − 2 Σ_{x∈H} deg_H(x)².

All edges removed at x have exactly one endpoint in N_H(x). The sum over x weights each vertex by its degree twice. For S uniform among independent s-sets, grouping children by their s+1 parents therefore gives the second level identity

    m_s h_{s+1} = E_s[r h] − 2 E_s Σ_{x∈R(S)} deg_R(x)².

The finite verification checks the underlying graph identity for every triangle-free graph through order seven. Since each induced residual is triangle-free, the identity applies at every level. This adds a degree second moment and a covariance to the existing variance budget. A quantitative bound at growing prefix sizes, strong enough for the exact asymptote, remains open.
