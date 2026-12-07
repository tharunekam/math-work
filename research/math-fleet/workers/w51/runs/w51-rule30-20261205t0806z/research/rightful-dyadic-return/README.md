# Quantitative dyadic recurrence for every normalized white-tail row

Eric Rowland defines the agreement length of a row and its dyadic return using reflected, translated Rule 30 coordinates. The first black site is position 1 in his convention. Here that position is indexed 0 and every subsequent initial bit is arbitrary. Starting at any time, positions 0 through `ceil(3n/2)` repeat after `2^n` steps. This gives the unconditional lower bound `a_R(n) ≥ 1+ceil(3n/2)` for every normalized row in this family.

Rowland proves a lower bound of `n+1` for the singleton in the discussion on page 242 and asks about the minimum across initial rows on page 250. His first six numerical minima, 1, 3, 4, 6, 7, 9, agree with the present lower bound. OEIS A094605 records the singleton diagonal periods. The finite data and the original nested-structure theorem are credited to the cited sources. This work supplies a uniform analytic lower bound and leaves the exact minimum and its asymptotic slope open.

Source: E. S. Rowland, *Local Nested Structure in Rule 30*, Complex Systems 16 (2006), 239–258. https://doi.org/10.25088/ComplexSystems.16.3.239

Sponsor recurrence: WolframInstitute/Rule30PrizeKit@46066f978db53af2857705061b9e08fad91203bb. Singleton data: https://oeis.org/A094605

The new Lean source depends on the exact three-column action at b101982f17e5a12382474010e57c144d2f6f7290. Its original stock compilation remains pending. This is a result about a moving edge and leaves the fixed center problem open.
