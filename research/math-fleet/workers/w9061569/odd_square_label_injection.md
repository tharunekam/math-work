# Local label injection removes all small-side even cuts

W9061569 G23. Continue the exact saturated odd-square extraction and unbalanced signed cut at da948139bc7c45e362288c82fee749b98d4c885a. Preserve W103 rounded-cut attribution. No canonical root proof or novelty claim.

Let D=2a+1>=5 be odd. Assume an actual simple C4-free graph on D^2 vertices with mean >=D and exactly aD high vertices of degree >=D+1. In the inherited H,M,C extraction, |M|=2a+2, X=A[H,C], Y=A[H,M], R=L[M,C]. The middle-label multigraph Rg has degree 2a-1. The simple graph Yg has degree a+t_i at middle label i, with t_i=1_T(i). Every high row selects a matching of R edges, covering precisely the labels not used by its Y row, by Y+XR^T=J. Each Y row is zero or two labels. For a cut B of M let b=|B|<=a+1, e=number of R crossing edges, e_i=crossing R degree of label i, y=number of Y crossing edges, y_i=crossing Y degree. Assume b is even.

## 1. Pointwise injection, not only a global matching capacity

For a fixed label i on either side, consider the y_i high vertices whose two Y labels are i and a label on the other side. Each of their R matchings must use an odd number of crossing R edges, hence at least one. None of those crossing R edges has label i, since the matching omits i. Moreover a crossing edge x (a low vertex of the original graph) can be selected by at most one such high vertex: two selections would give two distinct common original neighbors of i and x, violating C4-freeness. Thus, without any asymptotic assumption,

    y_i+e_i<=e.

Equivalently count incidence pairs: sum_h u_h X_hx + R_ix <=1 for each crossing x, where u_h indicates the high rows just described, and u_h <= sum_x u_h X_hx. Sum in both orders. The same statement holds for odd b with y_i replaced by the internal Y degree, since those Y rows have even omitted label count in B and must select an odd crossing count.

Summing the even-cut inequality on B gives

    y<= (b-1)e.

It also holds on the other side. Since y_i>=a+1-b and some e_i>=1 if e>0, we obtain b+e>=a+2, with no threshold on a or e. The previously allowed b<=e small-side branch is no longer needed. More quantitatively,

    (b-1)e>=b(a+1-b).

For b=2, writing mu_ij for the multiplicity of the edge between the two labels and y_ij for their common H codegree (0 or 1), the inequality reads
    mu_ij + max(deg_Y(i),deg_Y(j)) <= 2a-1+y_ij.
Hence mu_ij<=a, and <=a-1 when y_ij=0. Every two-label cut has at least 2a-2 crossing edges. This directly excludes two-label two-edge cuts for a>=3, regardless of defect rank or nonsquare assumptions. (At a=2 a two-label cut is already almost balanced.) This is a new actual-graph argument; the old tensor rank bound remains useful when stronger at small rank.

## 2. Exact almost-balanced two-edge cut

Take e=2. The local bound b>=a, even b<=a+1, forces b=a when a is even and b=a+1 when a is odd, for every a>=2. The old reverse count gives y=2a+e_T-2 epsilon, epsilon in {0,1}, e_T number of the crossing edges in T_C. For b=a (a even), y<=(a-1)e=2a-2, forcing simultaneously

    y=2a-2, e_T=0, epsilon=1.

In particular the crossing edges have distinct endpoints on both sides and the two associated low vertices are in U. They have exactly one common high neighbor. Every smaller-side label saturates y_i+e_i=2, because their sum is y+e=2a. Since deg_Y(i)=a+t_i, their internal Y degree is a-2+t_i+e_i<=a-1, so t_i+e_i<=1. The two crossing endpoints in B belong to U; the complement of Yg[B] is a matching, with degree 1-t_i-e_i at i. These assertions are exact, not asymptotic.

If b=a+1 (a odd), y<=2a; hence e_T<=2 epsilon. In particular if the crossing edges cannot occur together in a high matching (e.g. they share a label), both crossing low vertices belong to U and y=2a. For y=2a, every label on both sides saturates y_i+e_i=2.

## 3. Sharper colour budget in the almost-balanced case

Use the inherited unbalanced signed ledger with ell=1 and e=2. Write tau=|T intersect M|, tau_B=|T intersect B|, V=||v||^2, VC=||v_C||^2, S=sum v. From the exact y above,

    V=2a-1-tau/2,  -S=a+1+tau_B-tau/2,
    2(a^2-2a-2+V+VC)<=V^2-S^2.

As 0<=tau_B and tau<=2a+2, expanding the last square difference gives
    V^2-S^2=(a-2-tau_B)(3a+tau_B-tau)
             <=(a-2)(3a-tau).
Dropping VC>=0 gives
    (a-3)tau<=a^2-6a+6=(a-3)^2-3.
For a>=4 this gives tau<a-3, hence integer tau<=a-4. This improves the previous a+9 bound. The hollow parity restriction tau divisible by four remains in force.

## Scope

Eliminates the entire two-label two-edge cut branch for a>=3 and the small-side branch of every even cut. The full extraction remains conditional on high-mean saturation; it does not eliminate arbitrary connected Rg, unrestricted irregular or regular witnesses, or prove the root. The local injection and the indicated arithmetic are formalization targets, not a claim of completed Lean verification.
