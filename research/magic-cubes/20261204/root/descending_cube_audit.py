#!/usr/bin/env python3
"""Independent exact residue checks for the descended-cube-value theorem.

No project arithmetic modules, symbolic packages, or floating point are used.
This is an ordinary finite certificate, not a Lean proof or root solution.
"""

import json
from pathlib import Path

PRIME = 19


class Dual:
    """F_19[epsilon]/epsilon^2, storing a value and its derivative."""

    def __init__(self, value, derivative=0):
        self.value = value % PRIME
        self.derivative = derivative % PRIME

    @staticmethod
    def convert(x):
        return x if isinstance(x, Dual) else Dual(x)

    def __add__(self, other):
        other = self.convert(other)
        return Dual(self.value + other.value, self.derivative + other.derivative)

    __radd__ = __add__

    def __neg__(self):
        return Dual(-self.value, -self.derivative)

    def __sub__(self, other):
        return self + -self.convert(other)

    def __rsub__(self, other):
        return self.convert(other) + -self

    def __mul__(self, other):
        other = self.convert(other)
        return Dual(self.value * other.value,
                    self.derivative * other.value + self.value * other.derivative)

    __rmul__ = __mul__

    def inverse(self):
        assert self.value != 0, "A denominator vanishes at the residue."
        inv = pow(self.value, -1, PRIME)
        return Dual(inv, -self.derivative * inv * inv)

    def __truediv__(self, other):
        return self * self.convert(other).inverse()

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        answer = Dual(1)
        for _ in range(n):
            answer = answer * self
        return answer


def double_cubes(pair):
    upper, lower = pair
    denominator = (upper + lower) ** 3
    return (lower * (2 * upper - lower) ** 3 / denominator,
            upper * (2 * lower - upper) ** 3 / denominator)


def audit():
    branch_checks = []
    for constant in (2, 6):
        linear_roots = [a for a in range(PRIME) if (a ** 3 + constant) % PRIME == 0]
        assert not linear_roots  # A cubic over a field is irreducible iff rootless.
        original = (Dual(-constant, 1), Dual(1))
        multiple4 = double_cubes(double_cubes(original))
        multiple16 = double_cubes(double_cubes(multiple4))
        for multiple, point in ((4, multiple4), (16, multiple16)):
            gap = point[1] - 1
            assert gap.value == 0
            assert gap.derivative != 0
            # d/du = (d/ds)*3u^2; u is a nonzero root of u^3+constant.
            branch_checks.append({"multiple": multiple, "residue_polynomial":
                                  f"u^3+{constant}", "gap_value": gap.value,
                                  "d_gap_d_s": gap.derivative,
                                  "irreducible": True, "simple_gap_zero": True})
    norm_checks = []
    for pair, constant, numerator, denominator in (
        ((-1, 0), 2, 1, 2),
        ((-1, "infinity"), 6, 5, 1),
        ((0, "infinity"), 2, 2, 1),
    ):
        residue = numerator * pow(denominator, -1, PRIME) % PRIME
        sixth_power = pow(residue, 6, PRIME)
        cube_residues = {pow(a, 3, PRIME) for a in range(1, PRIME)}
        assert residue not in cube_residues and sixth_power != 1
        norm_checks.append({"branch_pair": pair, "residue_polynomial":
                            f"u^3+{constant}", "norm_residue": residue,
                            "sixth_power": sixth_power, "is_cube": False})
    return {"prime": PRIME, "method": "independent dual-number recursion and residue enumeration",
            "branch_checks": branch_checks, "norm_checks": norm_checks,
            "all_checks_pass": True, "full_root_solution": False,
            "lean_checker_receipt": False}


if __name__ == "__main__":
    receipt = json.dumps(audit(), indent=2) + "\n"
    Path(__file__).with_suffix(".json").write_text(receipt)
    print(receipt, end="")
