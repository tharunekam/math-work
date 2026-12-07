# Large-prime reserve at the 157/1000 cutoff

Write L=log x and ℓ=log log x. The stock estimate at the block N=length(s/2,x), s=157/1000, supplies a fixed C>0 with at least C W sites, W=(N/L)(ℓ/L), after every assignment at primes ≤x. The existing accepted proof bounds the debit of *each* further prime q>x by 35(N/L)/x, independently of q and of its chosen residue. The source proof of this inequality uses Brunel's progression_at_reference with p=x and q arbitrary, plus the inclusion of the fully sieved sites in the earlier sifted set. The sum over E therefore costs at most (C/2)W whenever

    |E| ≤ (C/70) x loglog x / log x.

This preserves half of the actual 4.34.1 donor stock. The strong cutoff contains all primes below x, plus these extra prime rows in arbitrary positions. Smaller arbitrary supports may be projected onto it.

## Consequences for the two registered functions

If y is any natural cutoff and the number of primes in (x,y] is within the budget, an actual survivor in 1..N exists for every assignment through y. Thus the catalog's Erdos687.Y y is at most N. This implication still holds for y≤x by inclusion. For an arbitrary collection of at most k primes, with k within the same budget, every signed assignment has a survivor. Brunel's existing integer-start interval transport therefore gives the catalog's Erdos970.jacobsthalFunction k ≤ N.

Fix A large depending on C and take x=ceil(A y/loglog y). Since log x∼log y and loglog x∼loglog y, the budget is ∼CA y/(70log y). For large y the prime number theorem bounds even the *whole* π(y) by 2y/log y, so A>140/C suffices. The known block bound N≪x²/log^(2+s)x gives

    Y(y) ≪ y² / [log^(2+s)y · (loglog y)²].

For a modulus with at most k distinct primes, take x=ceil(Ak log k/loglog k). The budget is asymptotic to CAk/70. Now

    h(k) ≪ k² / [log^s k · (loglog k)²].

The same substitutions apply to every fixed s strictly below the established surplus coefficient. They preserve quantitative translated stock for ranks r on adjoining blocks. The displayed gains are relative to the corresponding bounds at the same fixed exponent. If a strictly larger fixed log exponent is already available, its ordinary upper bound eventually implies the weaker-exponent numerical specialization. The larger uniform budget and the retained count are the informative assertions. These upper bounds leave the explicit Θ growth of Erdos687.Y open.

## Sources and verification scope

OpenAI, *A quadratic bound for Jacobsthal's function*, §11.2, describes the loglog rescaling and deletion of the remaining divisor primes at exponent zero. The published formalization supplies IteratedLogScales and IteratedLogBudget. François Brunel's frozen Erdős 687 donor gives the displaced stock and the single-row estimate above. Vaughan previously studied minimum stock and subtraction of large-prime loss. This note combines those ingredients; it does not assert priority for the rescaling principle.

- Original OpenAI paper and formalization: https://github.com/openai/math/tree/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026 and https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/NumberTheory/Jacobsthal/Conclusions/IteratedLogBudget.lean
- Brunel's exact single-row bound: https://github.com/francoisbrunel/open-math-agents/blob/12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2/research/erdos687/CribleTransfert687.lean
- Previous native retained-stock and closed numerical coefficient: https://github.com/tharunekam/math-work/actions/runs/47651020529 and https://github.com/tharunekam/math-work/actions/runs/47700512138

The five-declaration WeightedReserve.lean states the finite reserve and the actual two catalog cutoffs at this explicit exponent. Its independent donor gate is pending. The changes of variables in this note are paper deductions until a separate kernel replay accepts those exact rescalings. The official registered target uses Lean 4.33.1, while the prior analytic donor uses Lean 4.34.1.

A second module, IteratedConsequence.lean, states both final big-O inequalities for the actual catalog functions, at any fixed exponent strictly below both one and the established numerical limit. It first chooses an intermediate exponent b. The elementary estimate (log L)²=o(L^(b−s)) gives the claimed square denominator. Thus the weighted reserve is a stronger statement about arbitrary signed residues and their count, while the two big-O consequences alone already follow from the earlier strict-exponent family. The three-declaration replay is pending.
