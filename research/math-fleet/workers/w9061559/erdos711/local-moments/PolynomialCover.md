# Row-wise polynomial covers of unrestricted intervals

This is a written proof, not a Lean or catalog checker receipt. It extends the common-polynomial criterion in [polynomial-shifts.md](polynomial-shifts.md). No claim of historical priority is made.

## A finite weighted Hall criterion

Let H,n be positive integers, let m be any nonnegative integer, put b=floor(H/n), and let D be any family of distinct rows from 1 through n. Let F_1,...,F_M be nonzero integer polynomials of respective degrees r_i<b, and suppose each d in D can be assigned an index i(d) such that d divides F_{i(d)}(m). For each slot 1<=y<=H define

    C(y) = sum over i with F_i(-y) != 0 of
             tau_n(|F_i(-y)|)/(b-r_i),

where tau_n(x) counts positive divisors of x at most n. If max_y C(y)<=1, then D has distinct divisible representatives in the interval (m,m+H+1). More generally for every E subset of D,

    |E| <= sum over y in N(E) of C(y).

Here N(E) is the union of the original divisible slots for E.

Proof: each row has at least b hits. At most r_i slots are zeros of its assigned polynomial. Retain the other hits, weighting each by 1/(b-r_i). Every row contributes at least one unit. If d divides m+y, then evaluation of an integer polynomial respects the congruence m=-y modulo d, so d divides F_i(-y). At a slot y with F_i(-y) nonzero there are at most tau_n(|F_i(-y)|) possible rows assigned i. Summing the retained weights by columns proves the displayed inequality, and Hall's theorem proves the matching assertion. Zeros are removed separately for each row; they need not be deleted from all rows at once.

In particular, if D is deficient, every polynomial cover with r_i<b has some y in N(D) with C(y)>1. This is a pointwise necessary condition for an arbitrary shift, not an average over m.

## Two-scale local residue sets

Fix C>0 and allow t=t(n)>=2 to be an integer. Let S_0,S_1 be finite nonempty sets of integer labels of absolute value at most n^C, with cardinalities h_0,h_1. Suppose the residue of m at each maximal prime power p^a<=n is equal to a member of S_0 when p<=n^(1/t), and to a member of S_1 otherwise. Assume

    h_0+t = (log n)^{o(1)},   t log(h_1+1)=o(log n).

Then every such m has a full matching of rows 1,...,n in n^{1+o(1)} slots, uniformly over the labels and the prime-power choices. In particular fixed t and h_0 and h_1=n^{o(1)} are permitted. This differs from taking a single product over all labels, which would have degree h_0+h_1.

For each subset T of S_1 of size at most t, use the polynomial

    F_T(X) = product over s in S_0 union T of (X-s).

Each row d<=n has at most t distinct prime factors greater than n^(1/t), since the product of t+1 such primes exceeds n. Assign T containing the labels of these prime factors. The polynomial F_T(m) is divisible by each prime power in d (including the small-prime powers), hence by d. There are at most (h_1+1)^t=n^{o(1)} polynomials, all of degree at most h_0+t.

For any fixed epsilon>0 choose H=ceil(n^(1+epsilon)). Uniformly over nonzero slot evaluations we have

    log(2|F_T(-y)|) <= log 2 + (h_0+t) log(1+H+n^C)
                     <= (log n)^{1+o(1)}.

The truncated-divisor estimate proved in polynomial-shifts.md gives tau_n(|F_T(-y)|)=n^{o(1)}, uniformly. Thus C(y)<=n^{o(1)}/(floor(H/n)-h_0-t)=o(1). The finite Hall criterion applies. The +1 converts usable slots to open-interval length. This extends the near-linear matching theorem to a subpower-sized label collection on the large-prime components without needing that collection to have polylogarithmically small cardinality.

## A counting barrier: such small covers cannot certify generic unrestricted shifts

Let P be the number of primes in (n/2,n], n>=4. Choose m uniformly modulo lcm(1,...,n). Let B,M,r be positive integers, and consider all lists of at most M nonzero integer polynomials of degree at most r and coefficients of absolute value at most B. The probability that some such list covers every prime row in (n/2,n] (each prime divides at least one polynomial value at m) is bounded by

    min(1, ((2B+1)^(r+1)+1)^M *
           min(1,2Mr/n)^max(0,P-M floor(log B/log(n/2)))).

Proof: for a fixed list, a prime can make a particular polynomial identically zero modulo p only if it divides a chosen nonzero coefficient. Each such coefficient of size at most B has at most floor(log B/log(n/2)) prime factors from this band, since their product is greater than (n/2) to that power. There are at most M times that many exceptional primes across the list. At each other prime a nonzero degree-at-most-r polynomial has at most r roots; the union of the roots of the list has size at most Mr. CRT makes m modulo these distinct primes independent and uniform. Each nonexceptional prime therefore has coverage probability at most min(1,2Mr/n). Multiply the independent bounds, and then union bound over the lists, padding each list to M with an empty symbol. This overcounts and so is valid.

If M,r,log(2B) are all n^{o(1)}, the bound is exp(-(1/2-o(1))n), by the prime number theorem. Indeed the log of the number of lists is n^{o(1)}, only n^{o(1)} primes can be exceptional, P=(1/2+o(1))n/log n, and log(2Mr/n)=-(1-o(1))log n. This shows a serious limitation of the polynomial-cover strategy: almost all unrestricted starting classes cannot be covered by any list in these size regimes, even when the list is chosen adaptively from m. It does NOT show that those classes fail matching; the separate shift-average result already shows that most succeed. A proof of the prize root must handle shifts beyond this certificate family.

The finite weighted inequality and counting bound are elementary. The asymptotic uses the truncated-divisor bound from the earlier worker note and the prime number theorem. No stock checker, kernel verification or root closure is asserted for this note.
