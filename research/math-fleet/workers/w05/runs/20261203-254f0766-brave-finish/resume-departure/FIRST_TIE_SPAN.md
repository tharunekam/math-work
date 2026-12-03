# A short binary collision for the first high denomination

Paper result. All notation and constraints are as in COMPLEMENT_GRID.md. In addition, suppose the first denomination after B is A=B+r with 0<r<B, and the only denominations up to B are its powers of two. Write r=Qu for Q=lowbit(r) and u odd, and put w=wt(u).

There is a denomination C with

    A<C≤A+Q min(u,2^{w+1}−1).

This is uniform in all higher positions of the set bits of u. It does not show that every subsequent denomination has a comparably close successor.

## The binary addition lemma

For every odd positive integer u of weight w, there exists t with 1≤t≤min(u,2^{w+1}−1) and wt(u+t)=wt(t).

For addition of two integers, wt(u+t)=wt(u)+wt(t) minus the number of output carries in binary addition. This follows by summing the digit equations u_i+t_i+b_{i−1}=sum_i+2b_i without positional weights (b_i are the output carry bits, b_{−1}=0). We construct t with exactly w carries and no digits at positions greater than w.

After processing the first j digits of u, while choosing the corresponding digits of t freely, the attainable numbers of carries cover every integer from 0 to j. Moreover for j≥1 one can attain j with outgoing carry 1, and one can attain 0 with outgoing carry 0. For j=1 this uses u_0=1. For the induction, when the next bit of u is zero, choosing zero for the next bit of t stops the carry regardless of incoming state; this preserves all counts 0 through j. To get j+1, extend the path of all outgoing ones using a one digit of t. When the next bit of u is one, choosing a one digit of t forces the next output carry regardless of incoming state, giving all counts 1 through j+1. The all-zero t still gives count zero.

If u_w=0, choose its w lower input digits to make w carries, choose digit w of t zero to stop, and set all higher t digits to zero. If u_w=1, necessarily w≥2, since u_0=1 also. Let b be the length of the run of ones of u starting at w+1, allowing zero. Then b≤w−2. Choose the w lower digits to get w−b−1 carries and choose t_w=1. The ensuing output 1 and the following b carry outputs, with all higher t digits zero, give exactly w. The constructed positive t is <2^{w+1}. Also t=u always solves the digit-weight equality by doubling. Choosing the smaller witness proves the lemma.

## Why a high denomination is forced

Use that t for u and suppose there is no coin strictly between A and A+tQ, including the latter endpoint in the absence hypothesis. Below the target n=A+tQ there can then be at most one copy of A in any payment, since tQ≤r<A. Among payments using A the shortest cost is 1+wt(t), by binary carrying of the residual tQ<B. Among the payments without A it is 1+wt(u+t), since n=B+Q(u+t), Q(u+t)≤2r<2B, and a B may be repeated. The costs agree and the two payments are distinct, contradicting uniqueness. Therefore a new denomination is needed by the asserted bound.

## Odd four-bit and five-bit departures at all large scales

For Q=1 and w≤5, the new coin has 1≤C−A≤63. For B≥128, every d in [1,63] has an expression d=sum U−sum V with each of U,V containing at most two distinct elements of {1,2,4,8,16,32,64}. This last finite inclusion can be checked by the exact loop below, or by hand by taking differences of the 29 binary masks of size at most two. Given the existing impossibility of a rank-at-most-two progression, RANK_STEP.md proves that a+sum E is the unique shortest multiset for every a≥B and each ≤2-element subset E of these powers, since all are <B. Thus the two prescribed optima A+U and C+V contradict uniqueness. Every odd first departure of weight 4 or 5 is excluded for B≥128. The externally reported 64-grid theorem covers B=64; smaller B can also be treated by finite searches already performed by other workers, but this note makes no independent claim about their Lean verification. The new bound itself covers all B.

    from itertools import combinations
    powers = [1, 2, 4, 8, 16, 32, 64]
    masks = {sum(e) for j in range(3) for e in combinations(powers,j)}
    assert len(masks) == 29
    assert set(range(1,64)) <= {x-y for x in masks for y in masks}

For larger w the short forced gap may itself have signed complexity three or more. The no-order-two progression theorem does not exclude that case. For Q>1 the new coin need not stay on the grid of step Q and its displacement can have many nonzero low bits.
