"""Exact scalar checks for SparseNextRankFeedback.md."""
from fractions import Fraction as Q
from math import factorial

a = Q(1, 3)
g = 6 * Q(384, 385) ** 4


def payoff(t):
    return t / (1 + t / 768)


assert Q(7, 16) ** 5 > Q(1, 64)
uniform_escape = Q(11, 20) / (64 * (a + Q(7, 16)) ** 3)
assert g - payoff(6 - uniform_escape) > Q(1, 400)
count = 256
cell_sum = sum(
    Q(11, 20 * count) * max(Q(1, 64), Q(i, count) ** 5)
    / (a + Q(i + 1, count)) ** 4 for i in range(count)
)
assert cell_sum > Q(119, 1000)
assert sum(Q(139, 100) ** j / factorial(j) for j in range(8)) > 4
harmonic_escape = Q(119, 1390)
assert g - payoff(6 - harmonic_escape) > Q(1, 16)
print("uniform deficit > 1/400; logarithmic deficit > 1/16")

k = 1024
g_nested = 6 * Q(k, k+1) ** 4


def nested_slack(escape, threshold):
    t = 6 - escape
    return g_nested - t / (1 + t/(2*k)) - threshold


assert nested_slack(uniform_escape, Q(1, 80)) == Q(
    1378341253620341009, 4593641483548868750000)
assert nested_slack(harmonic_escape, Q(7, 90)) == Q(
    28063755025430651, 18907924066642968750)
print("K=1024 uniform deficit > 1/80; logarithmic deficit > 7/90")
