"""Independent exact arithmetic for the four uniform estimates in the cutoff proof."""
from fractions import Fraction as Q
from pathlib import Path
import json

delta = Q(1, 256)
series_errors = [
    delta / 4 + delta**2 / 2,
    delta / 16 + delta**2 / 4 + delta**3 / 2,
    delta / 32 + delta**2 / 16 + delta**3 / 4 + delta**4 / 2,
]
assert Q(1, 8) - series_errors[0] > Q(125, 1024)
for center, error, low, high in (
    (Q(1, 16), series_errors[1], 63, 65),
    (Q(5, 128), series_errors[2], 39, 41),
):
    assert Q(low, 1024) < center - error <= center + error < Q(high, 1024)

y = Q(1, 65536)
assert (delta / 5)**5 < y**2
dy = Q(5, 32 * 64) + y / 2
assert dy < Q(1, 256)
assert y < Q(63, 1024)
margin = Q(39 * 125 - 65**2, 1024**2)
perturbation = 2 * Q(65, 1024) * y + y**2 + Q(41, 1024 * 256)
assert margin - perturbation > 0
receipt = {
    "series_error_caps": list(map(str, series_errors)),
    "Y_over_Tprime_cubed_upper": str(y),
    "absolute_Yprime_over_Tprime_squared_upper": str(dy),
    "unperturbed_derivative_margin": str(margin),
    "absolute_perturbation_upper": str(perturbation),
    "remaining_margin": str(margin - perturbation),
    "result": "PASS",
}
print(json.dumps(receipt, indent=2))
