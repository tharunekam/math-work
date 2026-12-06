# Moving pair potential for a black boundary

The finite computation uses an eighteen-cell word immediately east of a black boundary. The delay function gives the first stable white-black pair. Advancing by that delay and dropping the two settled cells gives the next word.

The complete transition check passed for every eight- or nine-tick initial word and every exterior completion needed for the next eighteen cells. This is 41,943,040 comparisons using unbounded integers. The independent fixed-width graph contains 8,784 consecutive high-delay states and 21,553 distinct edges.

The potential takes values from zero to four and satisfies

```
3 * delay(current) + potential(next) ≤ 26 + potential(current).
```

For delays at most seven, the bound on the potential supplies one unit of spare margin. The six-step cycle with delays 8, 9, 8, 9, 9, 9 attains equality throughout the abstract model.

Summing the transition inequalities gives

```
total elapsed time for n pair resets ≤ floor((26*n + 4) / 3).
```

This would give sixteen settled cells by seventy ticks. Combining the resulting full-black shield with the existing light-ray argument would give a white-ended-run threshold approaching twenty ticks per three pairs. The associated period-exclusion slope approaches five eighths. The concrete transition certificate and the physical transfer await Lean verification.

The published nine-tick first-pair bound and the general relay-to-period argument are credited to Rule30PrizeKit. The pinned Rule30PulseRelay.black_fraction statement uses 7*P+29≤11*r. The earlier local forty-four-tick certificate remains a separate pending kernel check. The canonical Rule 30 center-column problem remains open.

The compact potential has 661 internal decision nodes. Every packed node field and every one of the 262,144 potential values was compared with the generated decision diagram. W51PairPotential.lean supplies the bounded reader, its modulus property, and the weighted path theorem with its local inequality as an explicit hypothesis. Its own kernel check is pending.
