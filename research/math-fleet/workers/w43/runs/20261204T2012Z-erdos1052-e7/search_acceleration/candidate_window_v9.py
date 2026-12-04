"""Evaluate the frozen High modulus-1155 cut with one candidate window per node.

Only the untrusted search is accelerated. Every selected cutoff must still
pass the unchanged exact guard and a final Lean certificate check.
"""
from bisect import bisect_left
from functools import lru_cache
from math import prod
from pathlib import Path
import sys

GENERATOR = Path(__file__).resolve().parents[1] / 'generator'
sys.path.insert(0, str(GENERATOR))
from quantized_cutoff_exact import ExactGridModel, round_cutoff
from sharp_model_base import LimitReached


def greater(a, b):
    return a[0] * b[1] > b[0] * a[1]


class WindowModel(ExactGridModel):
    """For fixed X, all trials use slices of the same complete candidate list."""

    @lru_cache(maxsize=131072)
    def cached_weight(self, prime):
        return self.residue_potential(prime)

    def cutoff(self, X, params, N):
        if not (self.requested_mode == 'high' and self.residue_modulus == 1155
                and self.reserved_none and self.mersenne_window and self.mersenne_odd_tail
                and not self.zero_mod5 and not self.terminal_packing):
            raise ValueError('Expected the frozen modulus-1155 High configuration')
        S, Z, opens, capacity = params
        high = max(5, N)
        while not self.rough(params, high):
            high *= 2
            if high.bit_length() > 512:
                raise LimitReached('cutoff bit cap')
        upper = self.window_multiplier * round_cutoff(N, high, self.mantissa_bits)
        self.window_X = X
        self.window_bounds = (N, upper)
        self.primes = []
        self.entries = []
        known = set(X)
        for p in self.range_candidates(X, opens, S, N, upper):
            if self.skip(p, known, S, Z):
                continue
            anchors = tuple(i for i, q in enumerate(opens) if (p + 1) % q == 0)
            self.primes.append(p)
            self.entries.append((p, anchors, self.cached_weight(p)))
        self.three_capacity = capacity - int(not any(self.seed(p) for p in X))
        # The frozen model repeats the three weight max(0,capacity-1) times.
        self.three_capacity = max(0, self.three_capacity)
        self.lhs = (self.pow256 + 1) * 2188 * S
        self.rhs = 2 * self.pow256 * 2187 * Z
        return super().cutoff(X, params, N)

    def sharp(self, X, params, L, V):
        if X is not self.window_X or not self.window_bounds[0] <= L <= V <= self.window_bounds[1]:
            return super().sharp(X, params, L, V)
        self.tested += 1
        anchors = [(V + 1, V - 1)] * len(params[2])
        three = (2 * (V + 1), 2 * V - 1)
        first_two = V
        finite_num = 3 * (V + 1)
        finite_den = 3 * V - 5
        begin = bisect_left(self.primes, L)
        end = bisect_left(self.primes, V, begin)
        for p, indices, weight in self.entries[begin:end]:
            if indices:
                for i in indices:
                    if greater(weight, anchors[i]):
                        anchors[i] = weight
            elif (p + 1) % 3 == 0:
                if greater(weight, three):
                    three = weight
            else:
                first_two = min(first_two, p)
                finite_num *= weight[0]
                finite_den *= weight[1]
        tail = (3 * (first_two + 1), 3 * first_two - 5)
        finite = (finite_num, finite_den)
        if greater(tail, finite):
            tail = finite
        lhs = self.lhs * prod(a for a, _ in anchors) * three[0] ** self.three_capacity * tail[0]
        rhs = self.rhs * prod(b for _, b in anchors) * three[1] ** self.three_capacity * tail[1]
        return lhs < rhs

    def live_children(self, N, U):
        """Identical ordered list to filtering the base enumerator on [N,U)."""
        i = bisect_left(self.primes, N)
        return self.primes[i:bisect_left(self.primes, U, i)]
