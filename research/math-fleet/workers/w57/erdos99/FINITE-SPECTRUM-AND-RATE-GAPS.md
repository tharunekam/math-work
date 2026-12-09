# Finite-spectrum flex rigidity and robust terminal angular-rate gaps

2026-12-08 UTC. Written mathematics only; not Lean-verified or independently reviewed. Two separate consequences of CYCLIC-TERMINAL-PHASE-OBSTRUCTION.md, using the contact-minimal selected optimizer and connected active skeleton from DIAMETER-COUNT.md. No claim of the root theorem.

## 1. Finite-frequency exact flexes cannot be nonrigid

Identify the plane with C. Let B be the selected contact-minimal triangle-free global optimizer, D>=3, and S its connected unit skeleton containing every diameter endpoint. Suppose a feasible continuous labeled motion of B on an interval with endpoint or interior point 0 (the original placement) has, for each x in S, a finite-frequency representation

    z_x(u) = sum_{j=1}^k c_{x,j} exp(i omega_j u),

where omega_j are distinct real numbers and coefficients are complex. Take a common finite list by adjoining zero coefficients. Then there are a single real omega and a common complex translation z(u) such that z_x(u)=z(u)+exp(i omega u)x on S throughout the interval.

Proof. For sufficiently small u every originally inactive unit and diameter inequality remains strict, by continuity and finiteness. By feasibility and contact minimality, every active edge has exactly its original length throughout this smaller interval. For one such edge xy, put a_j=c_{y,j}-c_{x,j}. The squared norm of its relative vector is the finite exponential sum sum_{j,k} a_j conj(a_k) exp(i(omega_j-omega_k)u), constant on a nonempty open interval. Distinct real exponential frequencies are linearly independent there: differentiating an identity of N frequencies at an interior point in orders 0 through N-1 gives an invertible Vandermonde matrix after multiplication by nonzero exponentials. If at least two a_j are nonzero, the positive largest frequency difference among the nonzero a_j is attained only by the maximum and minimum frequencies. Its coefficient is a_max conj(a_min), nonzero, a contradiction. Thus precisely one a_j is nonzero on each active edge, and its value is y-x by evaluating at 0.

The maps x -> c_{x,j}, after adding an arbitrary common translation to one map if necessary (in fact their sum is x at 0), are exact additive phase potentials of the type in CYCLIC-TERMINAL-PHASE-OBSTRUCTION.md. Each nonempty phase has a diameter row: otherwise dilating that potential by 1+epsilon, keeping the other potentials and the sites outside S fixed, strictly increases its unit edges, preserves all other active distances, and keeps all finite inactive slacks for small epsilon; this contradicts contact minimality. That prior ordered boundary inequality excludes two or more diameter colors for D>=3 because L<=2t and t<=pi D. Consequently every active edge has the same frequency. Along paths in the connected unit skeleton, z_y(u)-z_x(u)=exp(i omega u)(y-x). Choosing a basepoint gives the claimed common translation. The identities hold on the entire original interval since the frequency coefficients are fixed. In particular no finite trigonometric-polynomial parametrization, even with incommensurable real frequencies, can supply a nonrigid feasible motion of the active skeleton. This does not exclude analytic or rational flexes with infinite Fourier expansions. Slack sites need not be rigid.

## 2. Robust angular-rate budget for infinitesimal motions

This part is independent of the finite-frequency assumption. Let v_x be a velocity field on S neutral on all unit and diameter rows (the first-order locking setting). For an oriented active row xy with displacement d=y-x, write v_y-v_x=alpha_xy Jd, where J rotates by +pi/2. Reversal leaves alpha unchanged. Assume the diameter rates have distinct extremes l<h and set s_xy=(alpha_xy-l)/(h-l). Define B_x=(-J v_x-l x)/(h-l), A_x=x-B_x, so on each active edge the increments are s_xy d and (1-s_xy)d respectively. All diameter s lie in [0,1], but unit rates need not. Set

    E=sum_{unit incidences e of the exterior walk} dist(s_e,[0,1]),

including both incidences of an exterior bridge, and let L be the exterior walk length, t the number of diameter chords. Give (A_x,B_x) the sum norm |A|+|B|. The lifted exterior walk has length exactly L+2E, since |1-s|+|s|=1+2 dist(s,[0,1]) on a unit edge.

List diameter chords in increasing projective direction, lift to 2t oriented chords with antipodal repeat, and denote their normalized rates by s_i, and angular gaps in one projective period by delta_i>0, sum delta_i=pi. At wraparound use the antipodal lift, and repeat the rate s_1. Each gap is at most pi (strictly for t>=2). By the cyclic hull-order proof of the previous note, the sum of distances between consecutive lifted chord displacements, restricted to a projective period, is at most L+2E: apply the triangle inequality to both endpoints over both oriented periods, and divide by two. Here lifted chord displacement is ((1-s_i)d_i,s_i d_i), with |d_i|=D.

For every consecutive pair its lifted displacement difference has norm at least each of
    |d_{i+1}-d_i| >= 1,
    2D |s_{i+1}-s_i|,
    2D sqrt(sin(delta_i/2)^2 + cos(delta_i/2)^2 (s_{i+1}-s_i)^2).
The first follows by summing the two coordinates, and diameter-vector separation. The second follows by reverse triangle inequality in each coordinate since s_i in [0,1]. For the third, choose orthonormal e,f along the angular bisector and its perpendicular; d_i=D(c e-a f), d_{i+1}=D(c e+a f) with c=cos(delta_i/2), a=sin(delta_i/2). The B-difference has components D(c Delta s, a(s_i+s_{i+1})); the A-difference has D(-c Delta s,a(2-s_i-s_{i+1})). Reflect the e-component of the A-difference, then add the two vectors and apply the Euclidean triangle inequality. This gives the displayed square-root bound.

In particular,
    L+2E >= 2D sum_i |s_{i+1}-s_i| >= 4D,
and
    L+2E >= 2D sqrt((sum_i sin(delta_i/2))^2
                      +(sum_i cos(delta_i/2)|s_{i+1}-s_i|)^2).
The second estimate uses the Euclidean triangle inequality for vectors with the displayed two nonnegative components. The total cyclic rate variation is at least 2, since it visits both 0 and 1. Thus if L<=2t, E>=2D-t (when positive). For instance a skeleton with t=D+o(D) must have E>=D-o(D) for every such velocity.

More sharply, let (a,b) be any gap in the normalized diameter-rate spectrum, 0<=a<b<=1, with both sides populated. Color by s<=a or s>=b. At least two projective neighboring pairs have mixed colors; let m be the count. The first and second per-gap bounds give

    L+2E >= t-m+2D(b-a)m.

If 2D(b-a)>=1 and L<=2t, this implies

    E >= 2D(b-a) - 1 - t/2.

If 2D(b-a)<1 the same last inequality is automatically true. Equivalently every spectral gap has width at most (t+2E+2)/(4D). If all exterior unit rates lie within the diameter-rate range, then E=0 and t<=pi D imply no spectral gap wider than pi/4+1/(2D). In particular, for D>=160, if all diameter rates are in [0,0.10] union [0.90,1], then E>= (1.6-pi/2)D-1 >0. Some exterior unit rate must be strictly outside the diameter-rate range. More generally if the two bands have width eta, 0<=eta<1/2, then E>= (2(1-2eta)-pi/2)D-1. This is an obstruction to approximate two-phase diameter rates, not merely to an exactly two-color potential. It does not require that unit rates themselves be close to the two phases.

The square-root estimate gives a further independent asymptotic refinement: if the largest projective diameter angular gap tends to zero, then sum sin(delta_i/2)=pi/2+o(1) by uniform small-angle approximation, and sum cos(delta_i/2)|Delta s_i|>=2-o(1). Hence L+2E >= (sqrt(pi^2+16)-o(1))D. For E=o(D) this forces t/D >= sqrt(pi^2+16)/2-o(1). The dense-direction hypothesis is additional, not known in general.

## Scope

No construction of a weak motion, no bound eliminating the overshoot E, no exclusion of arbitrary analytic flexes, no fixed-cardinality diameter shortening for general optimizers, no original nonunit matching exclusion. Section 1 applies only to the selected contact-minimal active skeleton, and Section 2 to a neutral velocity on that skeleton with nonconstant diameter angular rates. Neither converts approximate triangles to exact triangles in the original configuration. Both are written mathematical results conditional on the previously established selected-core boundary and contact-minimality lemmas. No kernel receipt or root submission.
