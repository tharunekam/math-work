# Reusing selected half policies across signed price cones

The `certified-greedy-bank.json` table contains 890 distinct triples `[I,J,style]` observed in certified charts of the original 13-site support 24543. Each fourth entry is the occurrence count used for ordering the triples. The global counts sum to 3,649. An owner-specific table precedes the 400 most frequent global choices when searching a face. The original verifier reconstructs each candidate on the actual target rays and checks every resulting coefficient.

Passing these triples as `seedPolicies` to `quickPriceCone` tries the same policy shapes at the new site's capacities. The physical vectors generally change from ray to ray. A row requires two disjoint independent sets in the current site order and a supported greedy tie rule. On another induced support, collect seed triples using that support's own local site order.

Original root 153 belongs to owner 4359. Its first geometric pull has thirteen opposite facets. Those thirteen facets all admitted a direct physical portfolio using the supplied bank. The complete stock replay checks 54 terms, 2,320 corner occurrences, and 256,642 mixed inequalities across the entire signed cone.

Starting with the supplied opposite-facet input, the following command rediscovers and checks all thirteen portfolios.

```sh
W113_PRICE_BANK=certified-greedy-bank.json node resume-selected-facets.mjs bank-example-root-153.json bank-root-153 0 20
```

The input begins with every one of the thirteen facets open. The output consists of `root-153.json` plus the full stock replay receipt.
