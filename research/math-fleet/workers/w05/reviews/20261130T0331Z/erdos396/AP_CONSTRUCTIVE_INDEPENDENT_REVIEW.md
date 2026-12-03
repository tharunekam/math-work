# Independent review: constructive failures in every arithmetic progression

Reviewer: `/root/fleet_control`. Review type: ordinary mathematics, independent of the draft author. **Verdict: pass for the exact final artifact described below.** No Lean compilation, official checker, or publication was performed by this reviewer.

Reviewed artifact: `FINITE_CRT_AND_AP_OBSTRUCTION.md`, SHA256 `e8f5e0070b6d39904d51a7e3b8db264ff25cd16f3c1f9f6e7d4b1fe2cf391f79`. The reviewer read the complete draft and independently checked all four statements: uniformly payable residues, finite CRT payment, constructive fresh-prime failures, and coexistence of finite payments with unbounded failures. The final provenance-only wording correction was inspected; it changes no mathematical statement or proof. The earlier skeleton review below remains a valid derivation of the draft's general-prime variant; the stronger final construction is audited separately below.

The reviewer also read the exact declaration `Research.Erdos396.BoundaryCarry.centralBinom_block_valuation` from `BoundaryCarry.lean` at owner-repository commit `c5d8bcb83f815fd6bb5e8e19ae830681c58f075d`, Git blob `db754515751af31d1427723b99320b97db6a4f1b`, reported source SHA256 `19b10e83768b00b391f2f7b4a6ec038dc829bb91abc9cdf25edb7a3ae60f5a1b`. Its only hypotheses are primality of `p` and `j<p^e`; no omitted positivity or no-carry assumption obstructs either use in the draft. The accompanying independent-kernel-check report was read as historical evidence, not counted as a new compiler invocation.

## Statement reviewed

For every positive integer modulus `M`, natural residue `a`, positive window length `L`, and bound `B`, there is an integer `n >= max(B,L)` with `n ≡ a (mod M)` for which `n.descFactorial L` does not divide `binom(2n,n)`. In fact one can explicitly specify a geometric sequence in the residue class whose sufficiently late terms all fail, with an unbounded valuation deficit at one fixed prime.

## Independently checked argument

Choose `r=a` if `a>0`, and `r=M` if `a=0`. Then `r>0` and `r≡a (mod M)`. Choose a prime `p` dividing `M+1`; then `p` is coprime to `M`. Put `T=phi(M)`, which is positive for `M>=1`. Euler's theorem gives `p^T≡1 (mod M)`. Therefore

`n_k = r * p^(T*k)`

is positive, lies in the required residue class, and tends to infinity.

For every prime `p`, every nonnegative integer `s`, and every positive integer `r`, Legendre's formula gives the exact scaling identity

`v_p(binom(2*p^s*r,p^s*r)) = v_p(binom(2*r,r))`.

Indeed the factorial-valuation summands at levels `i<=s` cancel exactly; reindexing the remaining levels `i=s+j` gives precisely the central-binomial valuation of `r`. This does not require `p` odd or `p` coprime to `r`.

Write `C=v_p(binom(2*r,r))`. Then

`v_p(binom(2*n_k,n_k)) = C`,

whereas

`v_p(n_k) = v_p(r)+T*k >= k`.

Thus every `k>=C+1` has more factors of `p` in `n_k` than in its central binomial coefficient. If additionally `1<=L<=n_k`, the positive descending factorial contains `n_k` as a factor. It therefore cannot divide the central binomial coefficient. The deficit is at least `v_p(r)+T*k-C`, which tends to infinity.

A convenient completely explicit bound is `K=max(C+1,B,L)`: since `r>=1`, `p>=2`, and `T>=1`, one has `n_k>=2^k>=k+1`, so every `k>=K` satisfies both size requirements as well as the valuation obstruction. This bound is deliberately loose.

## Fresh-prime and fixed-CRT strengthening

For a finite set `F` of prescribed primes, choose `p` to divide

`M * L! * product(F) + 1`.

That positive integer is at least two. Such `p` is coprime to `M`, is not in `F`, and satisfies `p>L`. The same proof applies. For `k>=1`, the only term of the length-`L` window divisible by `p` is its first term `n_k`; therefore the descending-factorial valuation is exactly `v_p(r)+T*k`, not merely bounded below by it.

Any consistent finite system of fixed congruences is a nonempty union of residue classes modulo a positive common modulus. In particular fixed divisors of every window offset, or exact fixed valuations expressed by finitely many congruences, can be included in that modulus. Applying the construction inside one allowed class preserves all those restrictions and supplies unbounded failures at a prime absent from the fixed finite set.

## Adversarial edge checks

- `M=1`: `T=phi(1)=1`; choose `p=2` in the basic construction. Congruences modulo one are valid. Do **not** replace `p^T≡1 (mod M)` with the false unconditional formula `p^T % M = 1`.
- `a=0`: choosing `r=M` is essential to retain positivity. Taking `r=0` would destroy the argument.
- `p=2`: the scaling identity remains valid; binary digit shifts add zero low digits and no new carries.
- `p|r`: allowed. Its contribution is the additional nonnegative term `v_p(r)` in the descending-factorial valuation.
- `L=0`: excluded and essential, since the empty descending factorial equals one and always divides.
- `M=0`: excluded and essential for the unbounded-progression statement.
- `n<L`: the theorem expressly avoids the trivial zero falling-factorial regime by requiring `n>=L`.

## Scope and limitations

This proves that no nonempty fixed finite congruence condition can certify that every sufficiently large passing endpoint satisfies the full divisibility condition. It does not prove absence of successful endpoints in any progression, zero density of successful endpoints, or failure of CRT combined with additional nonperiodic selection. It does not settle the original Erdős 396 existence/propagation target. No novelty claim is warranted without separate prior-art review.

The constructive geometric sequence provides a logarithmic-in-size count of explicitly described failures. A prime-number-theorem asymptotic such as `N/(d*phi(m)*log N)` belongs to a different prime-based construction and requires additional analytic input; it is neither needed nor asserted here.

## Independent numerical sanity check

Using separately written exact-integer Python, the reviewer checked 840 combinations with `1<=M<=12`, `0<=a<=2M`, and `0<=k<=4`. For each, the progression congruence, central-binomial scaling valuation, and endpoint valuation formula agreed. For `n<=3000`, direct integer binomial coefficients additionally verified the valuation and descending-factorial nondivisibility for all `1<=L<=min(n,8)` whenever `k>=C+1`. All checks passed. These finite checks are diagnostic only; the proof is the argument above.

## Audit of all statements in the frozen final draft

### Lemma 1: payable residue — pass

For `P=p^e`, `e>=1`, `0<=j<p`, and positive `n-j`, the integer congruence `n-j≡-P (mod P^2)` implies `n-j=P*q` with positive `q≡-1 (mod P)`. Thus `p` does not divide `q`, and the valuation is exactly `e`. The checked block identity first bounds `V_p(n)` below by `V_p(q)` and then bounds `V_p(q)` below by `V_p(P-1)`. The latter equals `e`: Legendre's sum contributes one at each level `1<=h<=e` and zero above. The displayed floor identities remain correct at `p=2,e=1`, and the positive quotient cannot create a hidden negative-index exception. The use of an integer congruence for `j-P` is essential and is stated correctly.

### Theorem 2: finite CRT — pass

All moduli are pairwise coprime by the stated hypotheses. The CRT representative is unique modulo their product, with an unbounded set of nonnegative representatives. For a paid prime `p>L`, exactly its selected offset `j_p` can be divisible by `p`; the differences between any two window offsets have absolute value below `p`. Lemma 1 gives its exact valuation and sufficient central-binomial payment. For an avoided prime, residues `-(i+1)` are nonzero because `1<=i+1<=L<p`. Positive window factors justify all valuation sums. Empty selected sets, modulus one, repeated offsets assigned to distinct primes, and `p=2,L=1` are all covered.

### Theorem 3: stronger fresh-prime obstruction — pass

The final draft chooses `H=max(2r,L)` and any prime divisor of `M*H!*product(F)+1`. This prime is greater than `H`, coprime to `M`, and outside `F`. Hence `2r<p`, so both `V_p(r)=0` and `v_p(r)=0`. The scaling identity gives `V_p(n_k)=0` for every `k`, and Euler preserves the residue class. For `k>=1`, the only window factor divisible by `p` is `n_k` itself, giving exact deficit `phi(M)*k`. Strict increase, unboundedness, nonnegative progression parameter, and the loose explicit bound on `k` all follow as stated. This proof needs no infinitude or distribution theorem for primes.

The draft's separate efficient variant correctly permits `p=2` and `p|r`, delays failure until the fixed central-binomial valuation is exceeded, and does not assert exact whole-window valuation when `p<=L`.

### Corollary 4 and target scope — pass

Apply Theorem 3 to the complete CRT period, enlarging the excluded finite set by the paid and avoided primes. Its geometric sequence remains inside the exact CRT class, so all finite payment and avoidance conclusions persist while a fresh prime has an unbounded unpaid valuation. The conclusion excludes a fixed congruence class as a sufficient all-prime certificate; it does not exclude successful members or discharge the original global existential target. The final draft consistently states these limitations.

## Final verdict

No substantive mathematical error or missing hypothesis was found in the frozen artifact. Approve it as independently reviewed ordinary mathematical research. The new lemmas, CRT packaging, and constructive sequence have not been Lean compiled or officially checked in this session; no original-problem solution, novelty result, submission, or acceptance follows from this review.
