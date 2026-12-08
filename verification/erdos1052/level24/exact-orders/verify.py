"""Recompute the exact multiplicative order of 53 for each certified seed."""
import argparse
import json
from pathlib import Path


def prime_factors(n):
    factors = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            factors.append(p)
            while n % p == 0:
                n //= p
        p = 3 if p == 2 else p + 2
    if n > 1:
        factors.append(n)
    return factors


def check(certificates):
    orders = []
    for row in certificates["rows"]:
        k, d, q = row["k"], row["d"], row["seed"]
        if k != 24 or d <= 0 or d % 2 != 1 or q <= 2:
            raise ValueError(f"Unexpected seed parameters at {row}")
        order = 2 ** (k + 1) * d
        if pow(53, order, q) != 1 or pow(53, order // 2, q) != q - 1:
            raise ValueError(f"Failed period or half-period for d={d}")
        residues = {p: pow(53, order // p, q) for p in prime_factors(order)}
        if 1 in residues.values():
            raise ValueError(f"A proper divisor is already a period for d={d}")
        orders.append({"d": d, "q": q, "order": order,
                       "residues_at_order_div_prime": residues})
    if len({row["d"] for row in orders}) != len(orders):
        raise ValueError("Repeated cofactor")
    return orders


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate_path", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(json.loads(args.certificate_path.read_bytes())), indent=2))
