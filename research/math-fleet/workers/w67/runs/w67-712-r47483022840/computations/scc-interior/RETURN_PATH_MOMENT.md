# Moment bounds for a fixed return path

Fix an oriented path w->b->v and let D consist of all opposite d such that v->d->w. Write g_i for the actual selected-face marginal, and use each letter also for its mass in displayed products. If the common face {w,b,v} is unavailable, every d with g_d<wb forces one of the two selected faces {w,v,d} or {b,v,d}. A distinct d contributes at least min(w,b)p_d to g_v. Consequently

    wb p(D) <= max(w,b) g_v + sum_(d in D) p_d g_d,
    sum_(d in D) p_d (wb-g_d)_+ <= max(w,b) g_v.

A sufficient test for the unavailable face is wb>g_v. Either other vertex of that face can also furnish the obstruction by its corresponding pair-marginal inequality. If w or b has zero mass the displayed bounds hold directly. This weighted bound on a full outgoing set only needs one return path prefix; it remains informative when some d have large enough marginals to pay their own opposite face. No stationary hypothesis or support-size bound enters the proof. At a stationary point one may substitute g_d=(6I_d-3r_d^2)/8 and use the established aggregate side-marginal budget.
