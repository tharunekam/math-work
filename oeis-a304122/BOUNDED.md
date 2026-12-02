# Exact bounded-window congruence covering

2026-12-02. This is the next generic research component after the
symbolic covering and primary-cover/sparse-exception extensions. It has not
been applied to the named open prize target, because exclusive ownership is
still unconfirmed. The current execution environment has no Lean/lake.
A Python certificate check is not a Lean kernel check or canonical acceptance.

## Why a finite search is strictly more permissive

Fix bases A,B >= 2, scale c >= 1, exponent minima a0,b0 >= 0,
an integer interval [L,U] with 0 <= L <= U, a finite set Q of square divisors,
and a finite set D of residual divisors, all >= 2. Residue restrictions may
be placed on pairwise coprime moduli, including the members of D.

For every n in the interval, a potentially valid representation has
s=c*(A^a+B^b) <= U-2. Enumerate ALL such pairs; discard a pair if some
q in Q has q^2 | A^a+B^b. Merge equal remaining shifts s for the search only.
Every final certificate still accounts for every exponent pair separately.

For a complete allowed CRT residue assignment, define C to be the set of
remaining shifts s for which some d in D satisfies n = s (mod d). This
set is constant on the progression. A necessary and sufficient condition
for *primary* coverage of candidate n is

    n <= min({s+1 : s not in C} union {U}).

Indeed a shift matters precisely when n-s >= 2. Shifts above that cutoff
need not be covered at all. This is much weaker than covering the whole
infinite exponent domain (or covering a fixed rectangle up to U).

There is one exact correction: the primary divisor may equal the residual.
Let D0 consist of those d in D for which no e in D is a proper divisor of d.
Define a finite set E={s+d : s remaining, d in D0} intersect [L,U].
A candidate satisfying primary coverage has a valid proper-divisor/square-
divisor certificate using the supplied family if and only if n is not in E.

Proof: A square-eliminated pair is already certified. For every other
admissible pair, primary coverage guarantees a d in D dividing p=n-s>=2.
If p is not itself such a divisor, d<p. If p equals a member of D, a proper
member of D divides it exactly when p is not in D0. Consequently a failure
of proper-divisor coverage after primary coverage is precisely a value
n=s+d with d in D0. This also covers composite divisors without treating
composite equality as a prime witness. If the family omits a proper divisor,
we intentionally exclude that equality; this is a limitation of the family,
not a claim of primality. Q and D need not contain only primes.

Thus complete interval search requires only finite shifts, CRT assignments,
and a finite exceptional-value exclusion. No joint exponent-period grid and
no infinite covering are necessary. The final verifier ignores the search's
heuristics and uses only explicit divisibility certificates.

## Exact pruning rules

At a partial CRT assignment, write the progression as n0 + j*m (j>=0),
where n0 is its least member >= L. Maintain an upper bound U' <= U.
For an unassigned coprime modulus d and allowed residue z, the earliest
member in its child progression is

    n0 + m * (((z-n0) * m^(-1)) mod d).

If that member is greater than U', this residue option is impossible.
For each viable residue option, a bitset records the currently uncovered
shifts that it would cover. These give three additional exact pruning rules:

1. If a shift cannot be covered by any remaining option, every feasible
   descendant must satisfy n <= s+1. Take the minimum of these bounds.
2. If K is the sum, over unassigned moduli, of the maximum number of
   uncovered shifts covered by a single viable option, at most K currently
   uncovered shifts can be covered. When there are more than K such shifts,
   the (K+1)-st smallest yields n <= s+1. This is an upper bound on total
   coverage, even when coverage overlaps. No heuristic pruning is used.
3. Every uncovered shift s <= n0-2 must be covered in all descendants.
   If its supporting modulus is unique, its residue is forced to s mod d.
   Conflicting forced residues prove that branch impossible. If a modulus
   has only one viable residue, it too is forced.

After these deductions, the search branches over all remaining choices of
one modulus. These branches partition the CRT possibilities. At a full
assignment the exact primary cutoff and exceptional set determine the first
eligible member. Therefore an exhaustive traversal proves only that no
certificate of the prescribed kind exists in this interval and family. It
cannot prove that a prime representation exists, nor solve any unbounded
conjecture. A resource stop is separately returned as `budget_exhausted`.

## A nontrivial finite-only example

Synthetic form A=2, B=3, c=1, a0=b0=0, n odd. Use D={2,5,11},
Q={2,3}. A universal primary cover is impossible: a=0 and b=0,2,4,6
produce shifts 2,10,82,730. None is divisible by 4 or 9. Residuals for odd
n are odd, so modulus 2 cannot cover them. One residue mod 5 covers at most
two of these four shifts, and one residue mod 11 covers at most one (the
four residues mod 11 are 2,10,5,4). Hence no choice of n's residues covers
all four shifts.

Nevertheless n=197 has an exact finite nonrepresentation certificate
using precisely this family: 39 admissible exponent pairs, 3 certified by
square divisors and 36 by proper residual divisors. The obstructing shift
730 does not arise in this finite candidate. `synthetic-finite-only-packet.json`
is verified by the standalone CLI. This is a synthetic demonstration, not
an answer to the selected prize problem.

## Verification and benchmark

- 33 regression/unit tests pass, including 600 synthetic windows checked
  against direct integer enumeration, baseline/optimized agreement, invalid
  certificate rejection, endpoint equality tests, and enormous-window tests.
- `benchmark.py` compares both search variants to independent direct
  integer enumeration on 1,000 additional deterministic synthetic windows.
  All results agree. The baseline visits 100,849 nodes; the optimized search
  visits 4,623 nodes (21.814x fewer). The optimized search makes 904 forced
  assignments and 649 cardinality prunes. This measures visited search
  nodes, not end-to-end runtime or expected performance on a prize problem.
- No target-specific search has been run by this extension.

Run:

    python -m unittest discover -v
    python benchmark.py
    python bounded_cover.py search synthetic-finite-config.json 197 197 --output packet.json
    python bounded_cover.py verify packet.json

The search supports optional exact residue restrictions. A larger interval
can be partitioned into disjoint windows or disjoint residue domains for
resumable work. Do not mark a budget-exhausted partition as searched. The
configuration, intervals, code hash, result, and resource status must be
preserved for every partition. New prize-specific searches must begin only
after the original coordinator has confirmed worker and target leases, with
current duplicate and site checks. Do not rely on historical ownership.
