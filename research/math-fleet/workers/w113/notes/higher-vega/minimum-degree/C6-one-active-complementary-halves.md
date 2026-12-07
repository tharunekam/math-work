# Two additional half selectors for one active diagonal

Under the hypotheses of C6-one-active-quadrants.md, assume s≤1/4 and
T=t_0≤1/6 but allow the inactive mass J=t_1+t_2 to vary. An active
diagonal requires T≥h≥1/12, so J≤1/6.

## Extending the quadrant construction

Use the same assigned pair of groups, one of A_0,B_0 and one X_j with
j∈{1,2}. Let k be the unused inactive index. In addition take all of A_k
if A_0 was selected, or all of B_k if B_0 was selected. This extra group
is isolated from both already selected groups and from the entire X_0
part subsequently used. The base mass is T+x_j+t_k=1/3, leaving exactly
R=1/6 from X_0. Relative to H=x_0/2 the excess is now e=J/2.

When a strong A_0/B_0 group is selected at a vertex of X_0, its degree
into that selected group is at most T, whereas its weak choice would
cost at most J−D with D=1/3−2T. When the strong X_j choice is selected
the bound is x_j, compared to D for the weak choice. Therefore we may
charge baseline J per unit and only

    max(T−(J−D), x_j−D)=max(h,T−t_k)≤T

per selected strong choice. The same quadrant fill as before has strong
incidence mass at most x_0/4+e=1/12+J/4 provided e≤H/2, or J≤1/9.
It follows that

    M ≤ J/6 + T(1/12+J/4) ≤ 1/72 + 5J/24.

In particular M≤1/50 for J≤11/375. This includes the earlier J≤1/72
region. Whenever X_1–X_2 is empty, the independent-side fill described
in the preceding note already gives M≤1/72 without restricting J.

## A complementary selector when the two inactive parts have more mass

Take X_0, A_1,B_1,A_2,B_2 in full. Their total mass is 1/3+J, and the
only allowed edges are the two cross-pairs between inactive outer parts,
of total energy at most 2t_1 t_2. There remains δ=1/6−J≥0. This mass
can be taken from a single one of A_0 and B_0 such that every chosen
vertex has degree into X_0 at most x_0/2.

To see this, the nonempty local diagonal after omitting isolates has
minimum degree at least h on both sides. If some nonisolated vertex sees
at least half the X_0 mass, every vertex in its diagonal neighborhood,
of mass at least h, sees at most the complementary half by triangle-
freeness. If there is no such vertex, the nonisolated A_0 set has mass
at least h and already consists of suitable vertices. Since T≤1/6
implies δ≤h, either construction supplies enough. Every added unit
sees at most J of the four inactive outer parts, and none of the
added vertices are mutually adjacent. Thus

    M ≤ 2t_1t_2+(1/6−J)(J+x_0/2)
      = 1/36−J/12−(t_1−t_2)^2/2.

This implies M≤1/50 whenever J+6(t_1−t_2)^2≥7/75.
