"""Exact-output acceleration of the frozen v9 cutoff, never mutates v9.

Only the generator's search interval changes; the final exact guard remains.
See ../research/QuantizedCutoffOptimization.md for the monotone-grid argument.
"""
from durable_sharp_v9_residue import Model
from sharp_model_base import LimitReached


def round_cutoff(n, u, bits):
    if not bits or u <= n:
        return u
    d = u - n
    shift = max(0, d.bit_length() - bits)
    unit = 1 << shift
    mantissa = (d + unit - 1) // unit
    if mantissa.bit_length() > bits:
        unit *= 2
        mantissa = (d + unit - 1) // unit
    return n + mantissa * unit


class ExactGridModel(Model):
    def cutoff(self, X, params, N):
        low = max(5, N)
        high = low
        while not self.rough(params, high):
            high *= 2
            if high.bit_length() > 512:
                raise LimitReached("cutoff bit cap")
        while low < high:
            if self.mantissa_bits and (round_cutoff(N, low, self.mantissa_bits)
                                       == round_cutoff(N, high, self.mantissa_bits)):
                break
            mid = (low + high) // 2
            if self.sharp(X, params, mid, self.window_multiplier * mid):
                high = mid
            else:
                low = mid + 1
        low = round_cutoff(N, low, self.mantissa_bits)
        if not self.sharp(X, params, low, self.window_multiplier * low):
            raise LimitReached("quantized cutoff failed its exact check")
        self.max_bits = max(self.max_bits, low.bit_length())
        return low, self.window_multiplier * low
