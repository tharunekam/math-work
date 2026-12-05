# Support of a null vector in a four-cycle-free graph

Let G be a finite simple graph with no four-cycle, of minimum degree d ≥ 1. If Ax = 0 for its adjacency matrix A and a nonzero real vector x, then at least d entries of x are positive and at least d are negative.

Take a positive entry at v. Each neighbor of v indexes a row of A whose weighted sum is zero. That row must contain a negative column. Two distinct rows through v cannot contain the same negative column, since that column and v would have two common neighbors. Thus the negative support has size at least deg(v). Applying the same argument to −x gives the positive-support bound. A nonzero vector has at least one sign, and every column meets a row, so both signs occur.

## The equality case

If exactly 2d entries are nonzero, each sign occurs d times. Each support vertex has degree exactly d. For each positive vertex v, all d negative vertices occur in the rows through v, exactly one per row. Indeed, the negative-column sets in these rows are disjoint and nonempty. The sign-reversed statement shows that every row meeting the support contains exactly one positive and one negative entry. Each ordered positive-negative pair occurs in a unique such row. The graph therefore has at least d² vertices. Row balance also forces every nonzero entry to have the same absolute value.

In particular, at order d²−1 a graph of minimum degree d cannot have a nonzero adjacency null vector of support ≤ 2d. This conclusion permits a null vector of larger support or an invertible adjacency matrix.

## Lean scope

KernelSupport.lean proves the two witness injections and their disjoint union into the nonzero support for integer weights and an arbitrary incidence system with the specified row intersection bound. For a simple graph the incidence columns are the open neighborhoods. The argument above gives the real-weight formulation and the equality characterization on paper.
