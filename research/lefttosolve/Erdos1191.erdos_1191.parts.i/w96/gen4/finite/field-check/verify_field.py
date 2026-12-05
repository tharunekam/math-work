"""Verify integer Sidon sums using an affine exponential graph over a prime field."""
import argparse
from fractions import Fraction
import hashlib
from heapq import merge
import json
from math import gcd, isqrt
from pathlib import Path


def sha256(data):
    return hashlib.sha256(data).hexdigest()


class Collision(ValueError):
    def __init__(self, kind, first, second):
        self.kind = kind
        self.first = tuple(sorted(first))
        self.second = tuple(sorted(second))
        super().__init__(f"{kind}: {self.first} and {self.second} both sum to {sum(first)}")


class AffineGraph:
    def __init__(self, p, g, multiplier, rotation):
        if p < 3 or any(p % d == 0 for d in range(2, isqrt(p) + 1)):
            raise ValueError("expected an odd prime")
        self.p = p
        self.modulus = p * (p - 1)
        if gcd(multiplier, self.modulus) != 1:
            raise ValueError("multiplier is not invertible modulo p(p-1)")
        self.inverse = pow(multiplier, -1, self.modulus)
        self.rotation = rotation
        self.powers = []
        value = 1
        for _ in range(p - 1):
            self.powers.append(value)
            value = value * g % p
        if value != 1 or len(set(self.powers)) != p - 1:
            raise ValueError("generator does not generate the nonzero field elements")
        self.square_root = [-1] * p
        for value in range((p + 1) // 2):
            self.square_root[value * value % p] = value

    def graph_coordinate(self, mark):
        p = self.p
        decoded = (mark + self.rotation) * self.inverse % self.modulus
        element = decoded % p
        if element == self.powers[decoded % (p - 1)]:
            return element
        return None

    def regular_pair(self, total, regular):
        p = self.p
        decoded = (total + 2 * self.rotation) * self.inverse % self.modulus
        field_sum = decoded % p
        product = self.powers[decoded % (p - 1)]
        midpoint = (field_sum + (p if field_sum % 2 else 0)) // 2
        radius = self.square_root[(midpoint * midpoint - product) % p]
        if radius == -1:
            return None
        first = regular.get((midpoint + radius) % p)
        second = regular.get((midpoint - radius) % p)
        if first is not None and second is not None and first + second == total:
            return first, second
        return None


def exceptional_row(mark, marks, exceptional):
    for other in marks:
        if other >= mark or other not in exceptional:
            yield mark + other, mark, other


def verify_sidon(marks, graph):
    if any(type(x) is not int or x < 0 for x in marks):
        raise ValueError("expected nonnegative integer marks")
    marks = sorted(marks)
    if any(a == b for a, b in zip(marks, marks[1:])):
        raise ValueError("duplicate input mark")
    regular = {}
    exceptions = set()
    repeated_coordinates = 0
    for mark in marks:
        element = graph.graph_coordinate(mark)
        if element is None:
            exceptions.add(mark)
        elif element in regular:
            repeated_coordinates += 1
            exceptions.add(mark)
        else:
            regular[element] = mark

    rows = (exceptional_row(x, marks, exceptions) for x in sorted(exceptions))
    previous = None
    checked = 0
    for total, a, b in merge(*rows):
        if previous is not None and previous[0] == total:
            raise Collision("exceptional/exceptional", previous[1:], (a, b))
        pair = graph.regular_pair(total, regular)
        if pair is not None:
            raise Collision("exceptional/regular", (a, b), pair)
        previous = (total, a, b)
        checked += 1

    n, r, e = len(marks), len(regular), len(exceptions)
    rr = r * (r + 1) // 2
    re = r * e
    ee = e * (e + 1) // 2
    if checked != re + ee or checked + rr != n * (n + 1) // 2:
        raise RuntimeError("pair-count invariant failed")
    return {
        "marks": n, "regular_marks": r, "off_graph_marks": e - repeated_coordinates,
        "additional_graph_lifts": repeated_coordinates, "exceptional_marks": e,
        "regular_regular_pairs_by_field_uniqueness": rr,
        "regular_exceptional_pairs_checked": re, "exceptional_exceptional_pairs_checked": ee,
        "integer_sums_checked_by_field_lookup": checked, "all_unordered_pairs_including_doubles": rr + checked,
    }


def verify_packet(witness, parameters):
    source = witness.read_bytes()
    packet = json.loads(source)
    with parameters.open("rb") as stream:
        header = stream.readline()
    horizon, prime, generator, multiplier, rotation, _search_bound = map(int, header.split())
    marks = packet["marks"]
    if type(horizon) is not int or horizon < 0 or packet["horizon"] != horizon:
        raise ValueError("witness and parameter horizons differ")
    if not isinstance(marks, list) or len(marks) - 1 != 2 ** horizon or marks[0] != 0:
        raise ValueError("expected a dyadic horizon packet beginning at zero")
    if any(type(x) is not int or x < 0 for x in marks) or any(a >= b for a, b in zip(marks, marks[1:])):
        raise ValueError("packet marks are not strictly increasing natural numbers")
    numerator, denominator = packet["coefficient_numerator"], packet["coefficient_denominator"]
    if type(numerator) is not int or type(denominator) is not int or denominator <= 0:
        raise ValueError("invalid dyadic coefficient")
    ratios = [Fraction(marks[2 ** k], (k + 1) * 4 ** k) for k in range(horizon + 1)]
    maximum = max(ratios)
    if maximum != Fraction(numerator, denominator):
        raise ValueError("incorrect claimed maximum dyadic ratio")
    graph = AffineGraph(prime, generator, multiplier, rotation)
    counts = verify_sidon(marks, graph)
    return {
        "horizon": horizon, "witness_sha256": sha256(source), "parameter_header_sha256": sha256(header),
        "verifier_sha256": sha256(Path(__file__).read_bytes()), "prime": prime, "generator": generator,
        "multiplier": multiplier, "rotation": rotation, "maximum_mark": marks[-1],
        "maximum_dyadic_ratio": str(maximum), "maximizing_levels": [k for k, q in enumerate(ratios) if q == maximum],
        **counts,
    }


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("witness", type=Path)
    cli.add_argument("parameters", type=Path, help="construction parameters; only its first line is used")
    opts = cli.parse_args()
    try:
        print(json.dumps(verify_packet(opts.witness, opts.parameters), indent=2))
    except (ValueError, KeyError, TypeError) as error:
        cli.exit(1, f"{error}\n")
