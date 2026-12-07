# Further necessary conditions after the two-by-two exclusion

Assume the same support-minimal compact counterexample to the square-cover inequality with coefficient K≥6. Write P=3D₂+KM=2D₁<1, let S contain the vertices with Uᵥ<1, and let δ=1−P>0. Every vertex has an incoming vertex from S.

## The pattern with five strictly active vertices

If S has two vertices a,c in one part and three in the other, each of the latter vertices receives from a, from c, or from both. The first two patterns each occur because a and c have incoming active vertices. Up to exchanging the cyclic names, the possibilities are a directed square with a duplicated opposite neighbourhood, or a directed square a→b→c→d→a together with e receiving from both a,c.

In the second pattern, write A,B,C,D,E for the five weights and α,β,γ,δ₀,ε for their positive residuals. Put R=α+γ, S₀=β+δ₀ and Z=D₁. Let x,y be the two full part masses. Let W consist of vertices in the part of a,c that receive from neither b nor d, and put w=mass(W). Every vertex of W receives from e, so

    w≤U_e=1−ε.

The stationary marginal at e gives ε²/2≤Aα+Cγ≤Z<1/2. Thus 0<ε<1. The outgoing covers of b,d,e and of a,c give

    x≤2−S₀+w,       y≤2−R−E.

The second bound subtracts E because e is counted in both outgoing neighbourhoods. Both full part masses exceed 1, so 1−R−E>0. The four square edges give

    A≤1−δ₀,       C≤1−β,
    B+E≤1−α,      D+E≤1−γ.

Multiplying by their associated residuals yields

    Z≤R+S₀−RS₀+E(ε−S₀).

On the other hand the first-moment inequality and the full part bounds yield

    Z≥1−(1−S₀+w)(1−R−E).

Subtracting these displays gives

    E(1−ε)≤w(1−R−E).

Consequently w>0 and, using w≤1−ε, one obtains

    2E+R≤1.

In particular E<1/2. The vertices in W have zero residual, so this also forces a positive amount of inactive mass in the part containing a,c. These conditions retain every vertex on a residual wall.

## Scaling all strictly active weights

For each v∈S let Uᵛ_S be its outgoing mass within S. Let M_j be the missing-face mass from faces with exactly j vertices in S, for j=0,1,2,3. Put

    E_S=Σ_{v∈S}pᵥrᵥUᵛ_S,
    Q_S=Σ_{v∈S}pᵥ(Uᵛ_S)².

Scale all weights in S by λ≥1. Every residual-wall row stays at zero, and the strictly active rows remain active for λ sufficiently close to 1. Stationarity and the right second derivative give

    3D₂−6E_S+K(M₁+2M₂+3M₃)=0,
    0≤6Q_S−12E_S+K(2M₂+6M₃).

Eliminating E_S yields

    Q_S≥D₂+(K/3)(M₁+M₂).

Thus the strictly active outgoing second moment bounds the missing mass crossing the active and inactive vertex sets. This statement also applies at residual walls.

## A quantitative single-vertex deletion bound

For h≥0 and any real z,

    0≤(z+h)₊²−z₊²−2h z₊≤h².

When z≥0 the expression equals h². When z<0 it equals (z+h)₊², which lies between 0 and h².

Delete a vertex v of weight pᵥ, retaining the induced orientation and induced missing cover. Since L>2+√2 and pᵥ<1, the retained mass exceeds 1. The smaller support satisfies the block inequality, so its objective P′ is at least 1. Taylor expansion in the single coordinate pᵥ is exact for the linear missing mass and the vertex's own variance term. The stationary first derivative cancels them, leaving

    P′−P=3Σ_{u→v}pᵤ
      [(1−Uᵤ+pᵥ)₊²−(1−Uᵤ)₊²−2pᵥ(1−Uᵤ)₊].

The scalar bound therefore gives

    δ≤P′−P≤3pᵥ²Σ_{u→v}pᵤ.

For a zero-residual vertex in the first part, the last incoming mass is at most mass(B)−1. For a strictly active vertex it equals mass(B)−1+rᵥ.

If the two strictly active vertex counts are m_A,m_B, domination gives mass(A)<m_B and mass(B)<m_A. The preceding deletion bound then implies

    |A|<m_B√(3m_A/δ),
    |B|<m_A√(3m_B/δ).

These are finite support bounds at a fixed positive violation gap. A gap-independent exclusion of the five-active patterns remains open.
