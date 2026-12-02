# External statement guard for finite nonrepresentation certificates

This is a complementary verifier, not a search for the prize target. Existing
finite packet verifiers check the claimed form in a packet against the form in
its own configuration; both can be internally consistent while referring to a
different problem. They also rely on the same `pairs` enumeration routine as
the producer. These are not defects in their advertised generic contract, but
are reasons to independently check the intended statement at submission time.

`independent_guard.py` imports only the Python standard library. Supply the
trusted form, candidate interval, and optional congruence restriction outside
the untrusted certificate. The verifier uses neither search counts nor search
code nor the packet's advertised search interval. It permits any genuine
proper divisor or square divisor, whether or not a search-family heuristic
would have selected it.

Proof of exact coverage: if `n = p + c*(A^a+B^b)` with prime `p`, then `p>=2`,
so `A^a+B^b <= floor((n-2)/c) = T`. Each summand is positive, so `A^a <= T-1`
and `B^b <= T-1`. Repeated integer division computes the exact floor-log
bounds without using floating point or the existing producer's power lists.
The verifier checks the whole rectangle and discards exactly those pairs whose
remainder is below 2. Each remaining pair must have a witness, either a square
divisor of the positive shift or a factor of the residual with quotient at
least 2. These conditions contradict squarefreeness or primality respectively.
Duplicate and unused witnesses are rejected. Empty domains are allowed only
if the external guard permits their candidate n. A resource-limit refusal is
not a mathematical verdict.

Example using the existing synthetic packet (not Sun's conjecture):

```
python independent_guard.py synthetic-segmented-packet.json --form 2 3 1 0 0 --low 197 --high 197 --modulus 2 --residue 1
```

Accepts all 39 obligations: 36 composite and 3 square witnesses. Trying the
same packet under the selected odd-branch form (2,5,2,1,0) correctly rejects it.

Fourteen tests passed, including 903 synthetic small input cases, 3363 exact
floor-log boundary checks, removal and duplication of all 39 witness rows,
36 residual-equality substitutions, wrong form/domain and resource limits.
No new search of the prize target was conducted. These are independent
implementation checks by the same assistant, not independent human or agent
review, Lean compilation, or proof of the conjecture.

The original checkpoint (5ebdfe55e667784c3c7b98fa74acca072c44933de3016a50e916488331d66f2a)
and segmented toolkit (76b027664e77fe8e2ab20d7d063901749c6f66f6d725ba5509d5fa1e63d6cafb)
were verified against their archive hashes and 42 individual payload hashes.
The control branch read returned e9a5b50615bb36bf3eb11106cc1c91ccba421724;
the required current-scope file returned HTTP 429. No ownership was acquired,
no shared write was attempted, and no target-specific development was started.
The Lean runtime was not present. Overall completion remains 3/11 gates.
