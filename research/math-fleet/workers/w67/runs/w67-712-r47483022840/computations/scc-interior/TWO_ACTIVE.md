# Excluding two strictly active vertices in each part

Let K≥6 and define P=3Σᵥpᵥ(1−Uᵥ)₊²+KM for a finite bipartite tournament with a square-hitting missing-face cover. Assume the target block inequality fails and choose a positive-support-minimal compact representative as in REDUCTION.md. That reduction applies for every K≥6. The boundary deletion pays a variance increase of at most six times the forced missing mass, and the larger missing coefficient covers that amount. Euler stationarity still gives P=2D₁.

Consequently all weights belong to (0,1), both part masses exceed 1, and every vertex has an incoming strictly active vertex. Strict activity means Uᵥ<1. The marginal stationary equation is

    Σ_{u→v}pᵤrᵤ = rᵥ²/2 + (K/6)Mᵥ,

where rᵥ=(1−Uᵥ)₊ and Mᵥ is the missing marginal.

Suppose there are exactly two strictly active vertices in each part. Every strictly active vertex has an incoming strictly active vertex. The four active vertices therefore induce a directed square. Name them in cyclic order a→b→c→d→a. Their positive weights are A,B,C,D, and their positive residuals are α,β,γ,δ. Define

    R=α+γ,       S=β+δ,
    Z=D₁=Aα+Bβ+Cγ+Dδ.

Let x and y be the total weights of the parts containing a,c and b,d respectively.

## The outgoing covers force every vertex to be active

The outgoing neighbourhoods of b,d cover the entire opposite part because every vertex receives an arc from an active vertex. Hence

    x≤U_b+U_d=2−S.

The outgoing neighbourhoods of a,c give y≤2−R. Since x,y>1, both upper bounds exceed 1. The usual first-moment bound Z≥x+y−xy therefore implies

    1−Z≤(x−1)(y−1)≤(1−S)(1−R),
    Z≥R+S−RS.                                             (1)

The four edges of the active square give

    A≤1−δ,       B≤1−α,       C≤1−β,       D≤1−γ.

Multiplying by α,β,γ,δ respectively and adding yields

    Z≤(1−δ)α+(1−α)β+(1−β)γ+(1−γ)δ
      =R+S−RS.                                             (2)

Every residual in this sum is positive. Equations (1) and (2) force all four edge bounds to be equalities. Thus every active vertex has outgoing neighbours only among the four active vertices. Any further vertex would receive an arc from an active vertex by the domination property, contradicting these equalities. The entire tournament consists of the directed square.

This conclusion also handles any vertices on residual walls Uᵥ=1. They have zero residual and would be further vertices in the preceding argument.

## The remaining square contradicts its stationary marginal

The cover contains a missing face of the square. Rotate the cyclic names so that the face is the directed path a→b→c. Its contribution gives M_c≥AB. Vertex b has residual r_b=1−C, and b is the only incoming vertex of c. The stationary marginal at c yields

    B(1−C)=r_c²/2+(K/6)M_c≥(K/6)AB.

Since B>0 and K≥6, this implies A+C≤1. The part containing a,c has total mass A+C>1, a contradiction.

Every positive-support-minimal counterexample for any K≥6 therefore has at least three strictly active vertices in one of its two parts.

## Exact arithmetic formalization

TwoActiveArithmetic.lean proves the product comparison, the forced equality of the four active edge bounds, and the final missing-path contradiction over arbitrary integer-scaled inputs. The scale is an arbitrary integer t. Nonlinear products are expanded and checked by the Lean kernel using Init.Omega and Init.Data.Int.Lemmas. All three exported theorem statements preserve their explicit hypotheses. The finite graph, compact minimization and derivative arguments remain the mathematical derivation above.
