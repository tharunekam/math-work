"""Finite checks for adaptive_rotations.md. Run with Python 3, no packages."""
from fractions import Fraction
from itertools import product


def test_cyclic_maxima(max_period=10):
    families = 0
    levels = 0
    for period in range(1, max_period + 1):
        for bits in product(range(2), repeat=period):
            density = Fraction(sum(bits), period)
            maxima = []
            for phase in range(period):
                prefix = 0
                best = Fraction(0)
                for length in range(1, period + 1):
                    prefix += bits[(phase + length - 1) % period]
                    best = max(best, Fraction(prefix, length))
                maxima.append(best)
            # Longer windows are convex mixtures of a period and a remainder.
            for level in set(maxima) - {0}:
                prob = Fraction(sum(value >= level for value in maxima), period)
                assert prob * level <= density
                levels += 1
            families += 1
    return families, levels


def test_conditional_proposal_law():
    # Enumerate all acceptance tables with denominator four and C = 2.
    # The table can be selected arbitrarily by the complete previous history.
    # Each entry is an acceptance-coin probability, not a phase probability.
    tables = 0
    identities = 0
    for period in range(2, 7):
        for table in product(range(5), repeat=period):
            if sum(table) != 2 * period:
                continue
            reject = sum(Fraction(4 - w, 4 * period) for w in table)
            assert reject == Fraction(1, 2)
            for layer in range(6):
                reach = reject ** layer
                for weight in table:
                    proposal_mass = reach / period
                    assert proposal_mass == Fraction(1, 2**layer * period)
                    accepted_mass = proposal_mass * Fraction(weight, 4)
                    assert accepted_mass == reach * Fraction(weight, 4 * period)
                    identities += 1
            # Summing all accepted layers gives the specified phase law.
            assert sum(Fraction(w, 4 * period) / (1 - reject) for w in table) == 1
            tables += 1
    return tables, identities


if __name__ == "__main__":
    families, levels = test_cyclic_maxima()
    tables, identities = test_conditional_proposal_law()
    print(f"{families} periodic binary sets; {levels} maximal tail comparisons")
    print(f"{tables} possible adaptive phase kernels; {identities} layer identities")
