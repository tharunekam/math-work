# Forward blocking with the final two sites fixed

This is an independent audit of the forward update used for the width-94 search. It makes no claim about that search's final extremal value.

Use zero-based sites \(0,\ldots,n-1\). Fix \(R=\{n-2,n-1\}\), and let all other already selected sites be below the newly selected \(x<n-2\). A future undecided site satisfies \(x<q<n-2\).

A four-term arithmetic progression containing both \(x\) and \(q\), with its other two sites already selected, has exactly one of these forms:

1. Both other sites lie below \(x\). Its sorted sites are
   \[
   x-2d,\ x-d,\ x,\ q=x+d.
   \]
2. One lies below \(x\), and the other is a fixed right endpoint \(r\). Its sorted sites are
   \[
   x-d,\ x,\ q=x+d,\ r=x+2d.
   \]
   Thus \(r-x\) must be positive and even.
3. Both are the fixed right endpoints. Since these are consecutive, the common difference is one:
   \[
   x=n-4,\quad q=n-3,\quad n-2,\quad n-1.
   \]

The hypotheses place every old site either below \(x\) or in \(R\), so these cases are exhaustive. No feasibility assumption is needed for this local witness classification.

## Reusable update

```js
function emitForwardBans(n, x, hasPrior, mark) {
  const limit = Math.min(Math.floor(x / 2), n - 3 - x);
  for (let d = 1; d <= limit; d++)
    if (hasPrior(x - d) && hasPrior(x - 2 * d)) mark(x + d);

  for (const r of [n - 2, n - 1]) {
    const gap = r - x;
    if (gap % 2) continue;
    const d = gap / 2, prior = x - d, q = x + d;
    if (d > 0 && prior >= 0 && q > x && q < n - 2 && hasPrior(prior))
      mark(q);
  }
  if (x === n - 4) mark(n - 3);
}
```

The caller supplies \(n\ge2\) and \(0\le x<n-2\). The callback only queries selected sites below \(x\); whether its underlying mask already contains \(x\) or the fixed right endpoints is immaterial. A repeated emission is harmless for an OR update.

The source also supplies an exact three-word adapter for \(n\le96\). It uses unsigned shifts when reading a word, and checks every output bit through site 95. Thus word boundaries 31/32 and 63/64, as well as unused high bits, are covered.

**Union the emitted bans with the existing bans.** A progression containing \(x\) may forbid a site that another old triple already forbids. The emitted set is the set witnessed by progressions containing \(x\), not necessarily the set difference between the updated and previous banned masks.

## Independent replay

The verifier first enumerates literal physical progressions
\((a,a+d,a+2d,a+3d)\) for every positive \(d\) fitting in the board. It does not generate these witnesses from the update formula.

For every width 2 through 20 and width 94, every \(x<n-2\), and every subset of zero, one, or two earlier sites, it checks:

- the complete new-witness set from those physical progressions against the three-case update;
- the three-word mask against that exact set;
- the full union of previous and emitted future bans against physical enumeration after selecting \(x\).

The union check uses a separately constructed table mapping each physical AP triple to its missing fourth site. Every fixture receives this check.

| Domain | Fixtures | Feasible choices | Already infeasible choices | Word comparisons | Full union comparisons |
|---|---:|---:|---:|---:|---:|
| Width 94 |129,858|129,708|150|129,858|129,858|
| Widths 2–20 and 94 |134,874|134,496|378|134,874|134,874|

Width 94 contains 1,426 physical four-term APs. Every comparison passed. The width 94 checksum is \(\texttt{9466712686298083454}\).

Checking prior subsets of size at most two suffices to test every possible new witness at any prefix size: a progression involving \(x\) and an undecided \(q\) uses exactly two other old sites. Old bans from any larger prefix remain present in the union. The three-case proof above gives the unrestricted statement.

Run with ordinary Node.js, without packages:

```sh
node verify_forward_fixed_endpoints.cjs
```

[Source](verify_forward_fixed_endpoints.cjs) · [Complete receipt](verification.json)

The computation was independently reconstructed in the W403 peer-review lane on 2026-12-07 and is separate from the root worker's three-word width 94 search. No search run, compiler run or signed submission was created by this audit.
