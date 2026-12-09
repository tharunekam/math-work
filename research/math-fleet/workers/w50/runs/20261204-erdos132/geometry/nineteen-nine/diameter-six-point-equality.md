# Six-point diameter equality propagation

Let the six distinct sites be `A,B,C,P,E,F`. Suppose

```
AC = BE = CE = CF = D
AP = BP = BF = L
AB = CP = S
AF = PE = T
L < D
S < D
```

The eleven-minor integer identity in `primary-ten-leaf198-h253-certificate.json` gives

```
2 (T² − BC²) (D² − L²) (D² − S²) = 0.
```

The two diameter gaps are positive, so `BC = T`. The three distances `AE,PF,EF` are unrestricted in the identity. The certificate was proved by exact integer coefficient replay at commit `2e49c6bb4146d23c8e3af59b528e115bfcf2cb6d`. The original normalized Lean companion is `Leaf198SixPoint.lean` at `57a1faab600532964c15346cee24bcc40b95d755`.

## Domain rules

`diameterSixPoint(n, diameters, rankCount)` returns a domain propagator with the result shape `{ok,changed,rule}`. Pair indices use increasing upper-triangular order. The diameter list defines the four required equal spokes. Each invocation checks that these spokes are fixed at the largest rank and that every possible L and S rank is below it.

When all three L edges, both S edges, and both T edges are separately fixed at common values, the target BC is restricted to T. If BC excludes T and one of the L or S groups is forced, the remaining group must contain unequal values. The propagator removes the common fixed value from its only unassigned member. With L and S fixed, fixing either T edge also removes that value from the other T edge whenever BC excludes it.

Only singleton equality forces a premise. Every branch with a possible differing value remains represented.

## Checks

Run `node diameter-six-point-equality-check.cjs` from this directory. It rejects the complete orbit198/H253 word and preserves all175 physical fixtures plus525 broadened assignments. The heptagon-derived twelve-point fixture exercises152 instantiated patterns.

The domain check enumerates6,561 assignments of two-value domains on the eight distinguished pair ranks and compares all removals with1,936 complete assignments satisfying both instantiated implications. It records80 changed domains and8 contradictions, with every removal supported by the exact logical relation.

The sampled m12 frontier replay following near-complete Gram propagation found no additional reductions in those particular prefixes. The implication also applies before the three cancelled pair ranks are fixed. Native verification of the Lean companion remains pending.
