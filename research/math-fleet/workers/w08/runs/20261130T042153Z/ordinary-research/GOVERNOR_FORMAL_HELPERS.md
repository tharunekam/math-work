# Formal governor-transfer helper packet

This packet is complementary research for Erdős396 in
tharunekam/open-math-agents. The five new Lean declarations are completely
written and independently reviewed, but have not yet been compiled.

The exact previously checked BoundaryCarry source is preserved as a prefix:
commit c5d8bcb83f815fd6bb5e8e19ae830681c58f075d, SHA256
19b10e83768b00b391f2f7b4a6ec038dc829bb91abc9cdf25edb7a3ae60f5a1b.

## Exact new statements

- If p is prime, p divides m, and j<p, then the p-valuation of the central
  binomial coefficient at m is at most the valuation at m+j. The proof applies
  the checked block identity with exponent1; it includes p=2 and m=0.
- If positive m divides its own central binomial coefficient, every prime p>j
  has its valuation in m paid at endpoint m+j. Primes not dividing m cost zero.
- If n>=L, p>=L, j<L, and p divides n-j, then n modp=j. Thus only one term in
  the window can contribute at such a prime.
- If every n-j for j<L is a governor, then every prime p>=L pays the entire
  descending product at endpoint n.
- Under that governor-run hypothesis, the exact valuation inequalities for
  primes p<L imply full divisibility. The empty window L=0 is covered.

The final theorem preserves the small-prime conditions: separate divisibility
of each window term does not by itself add their valuations at shared primes.
No governor run or full Erdős396 endpoint is constructed in this packet.

## Execution inputs

GovernorTransfer.lean is the standalone source. GovernorTransfer.guard.lean
contains five named declarations with explicit root-qualified theorem types,
no imports, and no commands. These are the inputs for the w10 helper verifier
introduced at commit23d1ce8a6dbfe829ad749cb226b05e92c54b0160. The direct-runtime
GovernorTransferAudit.lean is retained separately and includes print commands;
it must not be substituted for the command-free source/guard input pair.

GOVERNOR_TRANSFER_REVIEW.json binds the exact source and named guard hashes.
The same review verifies ProgressionObstruction.guard.lean against the four
previously independently reviewed, still-uncompiled progression declarations.
The source of that other helper remains immutable in w06 checkpoint5b80d3f.

All new verification remains pending actual pinned Lean compilation, exact
statement guards, complete transitive-axiom reports and retained logs. Reusing
the old checked prefix does not certify the extension. A helper verdict is
separate from an exact catalog acceptance or a novel theorem claim.

The ordinary quantitative continuation is in GOVERNOR_TRANSFER.md; it is a
different artifact and has not been formalized by this helper packet.
