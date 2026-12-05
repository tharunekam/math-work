# Erdős 470(ii), primitive weird numbers

The exact target is `Set.Infinite Erdos470.PrimitiveWeird`. The research skeleton contains one open root proof. Only a passing official checker on the exact original statement qualifies for submission.

## Filed reductions and remaining mathematical work

The pinned upstream snapshot is `ab2cc0806bb982e6b8a0704a38fea3a2556dd2dc`. Reductions R1, R2 and R3 give sufficient prime configurations and turn unbounded exponents into infinitude. The first reduction uses Melfi's near-dyadic prime criterion. The published infinitude theorem assumes a uniform short-prime-gap bound. An almost-everywhere estimate alone allows all dyadic centers to be exceptional.

R2 admits a useful change of variables for measuring the prime-distribution obstacle. Put `t = 2^(k+1)`, `s = t-1`, and `u = p-s` where `p>t`. In the integers the abundance is

```text
A = s*(p+1)*(q+1) - t*p*q = s*(p+1) - u*q.
```

Thus `0 < A < q` gives precisely `s*(p+1)/(u+1) < q < s*(p+1)/u` using rational bounds. Since `A ≡ -u*(q+1) mod p` and `t=p-u+1`, the condition `A mod p ≥ t` says exactly that some multiple `j*p` lies strictly between `u*q` and `u*(q+1)`. Equivalently, `q=floor(j*p/u)` with `u∤j*p`. The desired unbounded existence of **primes** in these sparse sets remains open here. Check pending reductions #190309 and #181558 for prior versions before considering any submission. Credit for R2 belongs to OrangeHeadz.

## Eligibility and prize provenance

The original theorem file was absent on canonical main and the official exact-path filing index returned an empty `earliest` object at 2026-12-05T05:28:15.364Z. The first-party account rejection view returned total 0. The pinned upstream `tools/oma.sh` documents that the merger republishes a cross-author exact-path index every 15 minutes. The supplementary fork and pull-request inventory is still running. The initial GitHub GraphQL object queries returned 502 in workflow 47484655233. The replacement audits all in-scope PR titles and heads, reads family-candidate manifests, checks each fork branch's root path, and records the official exact-path answer separately.

Erdős Problems attributes the $10 offer to the odd weird number question, part (i). The shared Left to Solve badge does not establish a prize for part (ii). See https://www.erdosproblems.com/latex/470 and Melfi, Journal of Number Theory 147 (2015), 508–514.
