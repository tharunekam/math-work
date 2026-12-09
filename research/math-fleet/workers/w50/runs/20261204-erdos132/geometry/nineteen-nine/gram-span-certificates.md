# Exact Gram certificates for observer words

The exporter in `gram-span-certificates.cjs` produces integral polynomial identities for individual observer words from the six-core census. The identities are checked by the existing `ReflectedGramCore` and `ReflectedGramSoundness` modules.

## Polynomial identity

Write (q_c) for the squared length assigned to color (c). For a chosen base site, the Gram entry associated with sites (i,j) is

\[
q_{0i}+q_{0j}-q_{ij}.
\]

Every three-by-three mixed minor vanishes for planar coordinates. The exporter finds an identity

\[
s\prod_{r=1}^{3} f_r(q)=\sum_t a_t M_t(q),
\]

where (s\) is a nonzero integer, each (M_t\) is a mixed Gram minor, and each factor (f_r\) is a named squared length or a difference between two differently named squared lengths. Distinct sites give nonzero observed squared lengths. The injective palette gives nonzero differences.

A modular row calculation selects independent equations. Exact integer Bareiss elimination produces the coefficients. The exporter then recomputes every polynomial coefficient over the integers. Each emitted Lean file independently checks the minors, the weighted suffix sums, the factor conditions, and the final identity using `decide +kernel`.

The initial sixteen witnesses passed sixteen exact integer identity checks and forty-eight corrupted-witness rejection checks. Their Lean source is queued in native run 48290222249.

## Physical encoding

`PhysicalCatalogueTransport.lean` reuses `PaletteEncoding.exists_encoding` and `PatternRestriction.Embedding`. The `Contains` predicate records that every indexed site belongs to the specified ambient set. Restriction and catalogue transport preserve that membership.

`ObservedGramExclusion.lean` handles unused palette entries. Given an injective finite real palette, it replaces a zero entry by (1+\sum_i|q_i|\). The replacement exceeds every original entry. Every measured edge retains its squared length because injective sites have positive distance. The existing reflected exclusion theorem then applies to the resulting nonzero palette.

## Moving six-core 4

The input core has word `000001200023415` in the pinned six-site catalogue. Its original 831-template hereditary index gives 331 empty algebra leaves and six generic profiles.

```text
030516
045062
126206
211660
311006
420260
```

All 331 algebra leaves have exact integral Gram identities. They are emitted in twenty-one bounded pages under `core-four-gram/`. The manifest records every source blob, profile and exported theorem.

The six generic profiles give 147 ordered pairs when repeats are included and the mutual edge has one of seven colors. Of these, 121 have an explicit omitted site and missing color. Their seven-site subconfiguration therefore fails the required seven-color saturation. The remaining twenty-six pairs have exact Gram identities.

`CoreFourGenericPairCover.lean` checks every packed pair word against the displayed core and profiles. It proves `excludes_measured_pair` for actual injective coordinates and an injective squared-distance palette. An independent replay checked all 7,056 upper-triangular labels, all 147 pair dispositions, and all 2,541 edge-absence checks.

## Composition with the fourteen-site theorem

The pair theorem supplies the generic completion step for core 4. The single-observer conclusion additionally needs the hereditary-index and observer-prefix coverage transport. The remaining 800 moving records, the finite records, and the geometric reductions have their research receipts and require their corresponding checked transports.

The final fourteen-site statement is relative to an ambient nineteen-site set with at most nine distances and at most one distance of unordered multiplicity between one and nineteen. In particular, the finite 13367 grades with maximum total order eighteen use the ambient nineteen-site hypothesis.

Native Lean acceptance is tracked per component in `fourteen-lean-transport-status.json`. The root theorem currently retains one `sorry`.
