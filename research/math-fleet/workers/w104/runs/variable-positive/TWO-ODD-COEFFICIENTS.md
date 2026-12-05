# A six-input theorem for two fixed odd coefficients

Fix odd positive integers u<v with v−u not a power of two. Write q=2^m. For all sufficiently large m the power x↦x^(u q+v) on GF(q²) has differential uniformity at least six. The same follows on interchanging u and v, since the qth power exchanges them. This conclusion concerns all positive odd pairs satisfying the gap condition, without coprimality conditions.

For u=1 use ALL-ODD-OFFSETS.md at a734f7b7b2ce29e5f3203e44359300e621545a38. Assume below u>1. Write v−u=sr with s=2^ℓ (ℓ≥1), r>1 odd, and u+v=2^j b with b odd. For b=1 the ground-field restriction is a Frobenius power and already supplies q inputs. Otherwise write b−1=2^L a with a odd. On relative-trace-one inputs x^q=x+1, setting T=x²+x gives

    x^(u q+v)+(x+1)^(u q+v)=T^u P_r(T)^s=f(T).

As before P_i(X²+X)=X^i+(X+1)^i. The degree D=u+s(r−1)/2 is odd. All finite ramification is above zero. The unique point above zero with odd multiplicity is T=0 of multiplicity u; all other points are the distinct nonzero roots of P_r. At each such root the ramification index and different exponent are both s, because f'=T^(u−1) P_r(T)^s.

## The trace polynomial is nonexceptional

If f were exceptional, each indecomposable factor over F₂ would be an odd-degree exceptional monomial or Dickson polynomial up to binary affine changes, by the coprime-degree classification used in the earlier paper. The outermost factor cannot be a monomial, as its odd prime ramification index would have to divide the pure 2-power s at the indicated roots. If s≥4, an outer Dickson double point can have only preimages of index s. Their inner local index is s/2, even, and the composite different exponent is at least s/2+2(s/2)>s. This is impossible.

It remains to treat s=2. For an outer Dickson factor, each point above one of its noncentral double points above zero must be unramified in the inner map: the only even local index in the composite is two. Every ramified point of the inner map must therefore map to the unique unramified centre of the outer factor above its branch value. The inner map again has only that finite branch value, exactly one odd point of index u in its fibre, and only unramified or double points elsewhere in that fibre. In fact no simple point lies above this centre: such a point would give index one in the original zero fibre, which has none. This same statement persists on peeling off each outer Dickson factor, including the absence of simple points above the selected centre.

As long as some double points remain in the new special fibre, an outer monomial is still impossible (its odd index would have to divide two). The finite decomposition therefore ends with a map in which the special fibre consists solely of the original point T=0 with multiplicity u. This last map has the form T^u+c. The peeled Dickson factors are linearly translated over F₂, and their centres align as above. Thus f would be D_t(T^u,1) for some odd t, up to the already fixed target centre zero. In particular every exponent occurring in f would be a multiple of u. But P_r has constant one and coefficient of T equal to one for all odd r≥3, so T^u P_r(T)^2 contains the term T^(u+2). This contradicts odd u>1. Hence f is nonexceptional in every case.

## The ground-field sheet

The nonexceptional f again supplies an F₂-defined geometrically integral component of two distinct tags with common output y. For any finite K=GF(q), adjoin the independent relative-trace-one lifts U_i²+U_i=T_i+η with Tr(η)=1. At infinity the monic odd degree D gives distinct simple-pole leading terms for the two tags. The full normal closure with all trace lifts branches only at zero and infinity as before. Its nonzero wild local characters have a simple pole in y^(1/D), since every conjugate tag has the form ζ y^(1/D)+O(1).

The normalized ground-field power is b, with derivative H_b(Z)=(Z+1)^b+Z^b. Its full cover is unramified at zero and the odd tame part of its infinity index is a. Here D>a. Indeed if s=2 then j≥2 and D=(u+v)/2−1=2^(j−1)b−1>b−1. If s≥4 then j=1, b=u+sr/2 and D=b−s/2; since r≥3 and a≤(b−1)/2 this again gives D>a. Thus the common tame pullback separates the wild pole orders of the two complete normal closures. Their geometric intersection is unramified at every finite place and at worst tame at infinity, hence trivial by Riemann–Hurwitz. The complete normal-closure proof, including the exact local H_b normal form, is in ALL-ODD-OFFSETS.md.

Consequently adjoining H_b(Z)=y gives a geometrically integral joint curve. Its five-variable model has degree at most δ=4(D−1)max(D,b−1). Removing infinity and T₁=T₂ costs at most 2δ places. For q≥δ^4, the normalization genus estimate and Hasse–Weil supply a rational point away from that boundary. For w²+w=η, the two pairs represented by x_i=U_i+w and the ground-field pair represented by the inverse 2^j-Frobenius of Z give six distinct inputs with the common required output.
