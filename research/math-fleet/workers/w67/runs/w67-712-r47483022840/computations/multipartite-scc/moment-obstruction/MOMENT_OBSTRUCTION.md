# Preserving outgoing moments can retain all six neighbourhood types

This example concerns support reduction while fixing the other side, its outgoing masses, and the total mass of the side being optimized.

Take three left colours of masses a=(1,2,3)/8. The six right colours have incoming patterns s₁={1}, s₂={2}, s₃={3}, d₁={2,3}, d₂={1,3}, d₃={1,2}. Delete nine ordinary faces. For i<j delete {left i,sᵢ,sⱼ} and {left i,dᵢ,dⱼ}. Also delete {left i,sᵢ,dᵢ} for each i. The twelve alternating squares are all covered. Restoring any one of these nine faces recreates a tetrahedron, so the missing set is inclusion-minimal. The finite script checks these assertions on all triples and quadruples.

Constrain the total right mass to 2 and each of the three left outgoing masses to 1. Writing the masses of sᵢ,dᵢ as vᵢ,wᵢ, these four linear constraints imply vᵢ=wᵢ=uᵢ and Σuᵢ=1. Indeed the three outgoing constraints give vᵢ−wᵢ=1−Σwᵢ for every i, and their sum together with total mass gives Σwᵢ=1.

At t=1 the left residuals vanish. Every right outgoing mass is less than 1, so its positive part is an ordinary square. Put A=Σaᵢ and

    cᵢ = 3[(1−A+aᵢ)²+(1−aᵢ)²].

The scalar K6 functional has the form F(u)=Σcᵢuᵢ+6M(u), where

    M(u)=a₁(Σuᵢ)²+(a₂−a₁)(u₂+u₃)²+(a₃−a₂)u₃².

Its unique minimum under the four moment constraints occurs at

    u*=(13/16,1/8,1/16).

The exact identity is

    F(u)−F(u*)=(3/4)(u₂+u₃−3/16)²+(3/4)(u₃−1/16)².

Both coefficients are positive and u* is in the interior. The six right masses are therefore all positive at the unique minimizer. A reduction to a smaller right support that preserves these four moments increases the functional. This provides a concrete obstruction to using the four moment constraints alone in a Carathéodory reduction for the fixed family.

The attained functional value is 1761/512, which exceeds 1. An argument restricted to potential violations of the block inequality would require an additional hypothesis.

Run `python moment_obstruction.py`. The standard-library replay checks all six coefficients of the quadratic difference exactly, the twelve squares, and inclusion-minimality of the nine missing faces.
