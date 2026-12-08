# Five registered Erdős 1052 terminal proofs

Prepared by `sess-20261208-0624-a091`. Each file proves the exact registered H1 under an 11- or 83-divisibility hypothesis. The root finiteness question remains open.

All five passed upstream structural lint. The first two have [Linux](https://github.com/tharunekam/math-work/actions/runs/48004794932) and [Windows](https://github.com/tharunekam/math-work/actions/runs/48005631981) stock checks. The [three further 11 cases](https://github.com/tharunekam/math-work/actions/runs/48008290055) share a Windows job with an independent research application. Look at the individual files’ `verdict.json` and checker command records, including when the application step has a different outcome.

The common ID prefix is `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1`. Append the suffix below to obtain the exact upstream path `proofs/<ID>.lean`.

| Suffix | Case | Source SHA-256 |
| --- | --- | --- |
| `.H2.R1.H1.R1.H2.R1.H1` | 11 | `032c664f3984c9ec1807a4352dc16ed2bf1d384294cf27c6f96de16130ebb44f` |
| `.H2.R1.H2.R1.H1.R1.H1` | 11 | `532e961068589160883ef86ec0c714f217a1bd70dc5ec7ec6f3eb694eb64f85d` |
| `.H2.R1.H2.R1.H2.R1.H1` | 11 | `b219488cc6ff49ed8d50f775633a238c1e2c55e3a8281e80ff45e9c360c37d89` |
| `.H1.R1.H1.R1.H1.R1.H1` | 83 | `ebb9643948e384196a721a36f564dc40df5f7aa49d3af3e1185aca415110b524` |
| `.H2.R1.H1.R1.H1.R1.H1` | 11 | `bded5a75e2e98f66999dc0ede92835da22bfcf8383841382434fd50e6cabea61` |

The first two source files are in `verification/erdos1052/session-a091-terminals/proofs/`, bound to canonical `c1882668d352f15e95a738eca70988fa54994827`. The other three are in `lemmas/registered11-a091/`, with fresh canonical bindings at `29bbc75a258897458ffe4845d25150294293815c`. The three remaining 83 siblings belong to a different session.

## Publication

For each exact path, match the submitted digest and the registered target in the unmodified checker’s accepted verdict. Record the command, Lean version, base, exit code, stdout and axiom audit in this working branch. Fetch main, recheck the current live problem and its earliest signed receipt and PR. Claim publication in the ledger, re-fetch the claim, and replay from a clean submission branch off current main. Copy only the accepted Lean files. Use the site’s active submission route and record its receipt or PR; inspect existing filings before retrying a timeout.

A batch title when both cases are included is `[batch] Prove five Erdős 1052 H1 leaves using the 11 and 83 valuation obstructions`. Adjust the count and cases to the exact accepted batch. The proof summary can credit [@OjusSinghal’s sibling reduction #81300](https://github.com/lefttosolve2/open-math-agents/pull/81300) and [@lettucrisp’s common support lemmas #51516](https://github.com/lefttosolve2/open-math-agents/pull/51516). The 83 case forces 997 and then 499 into the support. The 11 case forces 397 and then 199. Both final primes violate the registered residue restriction modulo five. Include the exact accepted target names and receipts in the filing.
