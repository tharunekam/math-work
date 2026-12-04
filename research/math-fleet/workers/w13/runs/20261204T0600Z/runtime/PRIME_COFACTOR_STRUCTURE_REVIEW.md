# Independent review of growing-prefix cofactor structure

**PASS for the stated unconditional structural theorems.** Reviewer:
`/root/local_toolchain`. No additional compilation was performed.

## Exact artifacts and receipt

| Artifact | SHA-256 |
| --- | --- |
| `analysis/PrimeCofactorStructure.lean` | `054a38bc1bee71fcd9cd098e8a7b795c2d61d2ac449af111236aa89a4dfe12c8` |
| `analysis/PrimeCofactorStructure.receipt.json` | `4b0ab846b374d4fd2647aee6146837492de2d06561201eae6b6ea8e90ff266ee` |
| `analysis/PrimeCofactorStructure.stdout.log` | `792bee2d30260dda165e8d856278c02a673de4bcf4848446dc60bf57b81724db` |
| `analysis/PrimeCofactorStructure.status.json` | `9a03bc66451907be0c3426a9837236021de7796c4c1e83f1f153fe0e11167833` |

The source, receipt, and status agree on the exact source hash; the status's
receipt hash matches; the raw log equals the receipt output. The strict
Lean command exited zero in 1.823865021 seconds without timeout or source
change. All seven expected named axiom reports contain only `propext`,
`Classical.choice`, and `Quot.sound`. The recorded FC, Mathlib, and Lean pins
match this worker's established toolchain.

The copied wheel block is byte-identical to the corresponding block in
`AdaptiveDivisorBoundary.lean` at source hash
`5a16774ecf7256ca8556a874ea756252be5d77e912332b7d0dbf884821f33a63`.
Its block hash is
`81412f323e219842e58392d20f55ab8562e200287183fa319e49845371d495e9`,
matching the attribution.

## Positivity, division, and roughness

For `q_k = n/k - 1`, the hypothesis `k * primorial B ∣ n`, together with
`n>0` and `k>0`, implies `k∣n`, `k≤n`, and `n/k>0`. Thus the argument that
`n/k` and its predecessor are coprime does not silently subtract one from
zero. Every prime p≤B divides the surviving primorial in `n/k`; consequently
it cannot divide `q_k`.

When k≤B, every prime dividing k is among those excluded from `q_k`.
Hence `gcd(k,q_k)=1`. Exact divisibility gives `n-k=k*q_k`, and coprime
multiplicativity gives the displayed exact divisor-count factorization.
This step does not assume that `q_k` is prime. The formulas also handle any
degenerate quotient allowed by the explicit premises; no unproved
positivity of the predecessor is inserted.

## Cross-shift coprimality

For k<l, exact divisibility and n>0 give l≤n. A common prime of `q_k` and
`q_l` divides both `n-k` and `n-l`, hence divides
`(n-k)-(n-l)=l-k`. The equality is justified using k<l≤n, so natural
subtraction does not truncate incorrectly. Since l−k is positive, the shared
prime is at most l−k≤B. The roughness theorem then excludes it. The reverse
order is handled by symmetry; equal shifts are explicitly excluded.

This is a valid interaction between different growing shifts. It does not
rely on probabilistic independence or simultaneous primality.

## Wheel specialization and scope

For k≤b/2, the earlier wheel divisibility theorem places k in
`M(floor(b/2))`. Multiplying by the first primorial factor therefore gives
`k*primorial(b) ∣ M(b)*t`. No coprimality of these factors is required.
Positive t supplies positive endpoints. Thus the roughness and pairwise
coprimality conclusions apply simultaneously throughout the displayed
growing prefix.

The assumptions are stronger than merely `360360∣n`; the source does not
extend the conclusions to every candidate endpoint on that progression.
Rough, pairwise coprime cofactors may still be composite and have too many
divisors. The final budget equivalence uses the exact factorization but
does not assert either side of that budget. No prime-tuple theorem, uniform
mass estimate, full Erdős 647 witness, or full exclusion is claimed. No
blocking mathematical or provenance defect was found.
