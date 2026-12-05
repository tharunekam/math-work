"""All positive m with 4*phi(m)=3*m+1 and at most six distinct prime factors.

Python 3.9+, GNU coreutils factor. Factor is an untrusted source of candidates.
"""

from functools import cache
from itertools import groupby
from math import isqrt, prod
import subprocess


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


@cache
def trial_prime(n):
    if n < 2 or n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


class CertifiedFactorizations:
    """Certify every factor of every requested number, including recursive dependencies."""

    def __init__(self):
        self.factors = {}
        self.proved = set()
        self.generator_count = 0

    def certify(self, numbers):
        pending = set(numbers).difference(self.factors)
        proposed_primes = set()
        while pending:
            require(min(pending) >= 2, "factorization requested below 2")
            inputs = "\n".join(map(str, sorted(pending))) + "\n"
            result = subprocess.run(["factor"], input=inputs, text=True,
                                    stdout=subprocess.PIPE, check=True)
            witnessed = set()
            dependencies = set()
            for line in result.stdout.splitlines():
                left, right = line.split(":")
                n = int(left)
                factors = tuple(sorted(map(int, right.split())))
                require(n in pending and n not in witnessed, "unexpected factor output")
                require(factors and min(factors) >= 2 and prod(factors) == n,
                        f"incomplete factorization of {n}")
                witnessed.add(n)
                self.factors[n] = factors
                proposed_primes.update(factors)
                dependencies.update(p - 1 for p in factors if p > 1000000)
            require(witnessed == pending, "missing factor output")
            pending = dependencies.difference(self.factors)
        for p in sorted(proposed_primes.difference(self.proved)):
            if p <= 1000000:
                require(trial_prime(p), f"failed trial-prime claim {p}")
            else:
                divisors = set(self.factors[p - 1])
                require(divisors <= self.proved, f"unproved factors of {p}-1")
                for g in range(2, min(10000, p)):
                    if (pow(g, p - 1, p) == 1 and
                            all(pow(g, (p - 1) // r, p) != 1 for r in divisors)):
                        break
                else:
                    raise ArithmeticError(f"no certified generator for {p}")
                self.generator_count += 1
            self.proved.add(p)


def divisors(factors):
    values = [1]
    for p, group in groupby(factors):
        multiplicity = sum(1 for _ in group)
        values = [d * p ** e for e in range(multiplicity + 1) for d in values]
    return values


def integer_pairs(height, oracle, terminal):
    candidates = []
    wide = []
    scanned = 0
    for factors, a, k, lower, upper in terminal:
        if upper - lower + 1 <= 256:
            for q in range(lower, upper + 1):
                scanned += 1
                r, remainder = divmod(a * (q - 1) + 1, k * q - a)
                if remainder == 0 and q < r:
                    candidates.append(factors + (q, r))
        else:
            wide.append((factors, a, k, lower, upper, a*a - a*k + k))
    keys = {key for *_, key in wide}
    oracle.certify(keys)
    for factors, a, k, lower, upper, key in wide:
        for u in divisors(oracle.factors[key]):
            v = key // u
            if u >= v:
                continue
            q, s = divmod(a + u, k)
            r, t = divmod(a + v, k)
            if s == t == 0 and lower <= q <= upper:
                candidates.append(factors + (q, r))
    print(f"size={height} two-factor prefixes={len(terminal)} "
          f"direct={len(terminal)-len(wide)} integers scanned={scanned} "
          f"divisor method={len(wide)} distinct K={len(keys)} "
          f"integral pairs={len(candidates)}", flush=True)
    return candidates


def enumerate_solutions(height, oracle):
    nodes = [0] * (max(height - 1, 1))
    terminal = []

    def extend(factors, d, a, remaining):
        nodes[len(factors)] += 1
        k = a - 3 * d
        require(k > 0, "nonpositive prefix defect")
        previous = factors[-1] if factors else 1
        lower = max(previous + 1, a // k + 1)
        upper = remaining * a // k
        if remaining == 2:
            terminal.append((factors, a, k, lower, upper))
            return
        for p in range(lower, upper + 1):
            if trial_prime(p):
                extend(factors + (p,), d * p, a * (p - 1), remaining - 1)

    if height < 2:
        candidates = [()] if height == 0 else [(5,)]
    else:
        extend((), 1, 4, height)
        candidates = integer_pairs(height, oracle, terminal)
        print(f"size={height} prefix counts={nodes}", flush=True)
    oracle.certify({p for row in candidates for p in row[-2:]})
    solutions = []
    for row in candidates:
        if all(oracle.factors[p] == (p,) for p in row[-2:]):
            m = prod(row)
            require(tuple(sorted(set(row))) == row and len(row) == height,
                    f"bad prime ordering at {row}")
            require(4 * prod(p - 1 for p in row) == 3*m + 1,
                    f"failed original equation at {row}")
            solutions.append(row)
        else:
            n = next(p for p in row[-2:] if len(oracle.factors[p]) > 1)
            divisor = oracle.factors[n][0]
            require(1 < divisor < n and n % divisor == 0, "invalid composite witness")
            print(f"rejected size={height} prefix={row[:-2]} pair={row[-2:]} "
                  f"because {divisor} divides {n}", flush=True)
    require(len(set(solutions)) == len(solutions), "duplicate solution")
    return sorted(solutions)


def main():
    oracle = CertifiedFactorizations()
    all_solutions = []
    for height in range(7):
        solutions = enumerate_solutions(height, oracle)
        for row in solutions:
            print(f"solution size={height} m={prod(row)} factors={row}", flush=True)
        all_solutions.extend(prod(row) for row in solutions)
    print(f"Exactly {len(all_solutions)} solutions: {sorted(all_solutions)}")
    print(f"Verified {len(oracle.factors)} complete factorizations and "
          f"{len(oracle.proved)} distinct primes, including "
          f"{oracle.generator_count} large-prime generator certificates.")


if __name__ == "__main__":
    main()
