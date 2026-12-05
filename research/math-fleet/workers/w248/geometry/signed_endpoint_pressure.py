"""Exact full symmetric-power moment certificate for registered modular geodesics."""
from fractions import Fraction as Q
from math import comb, factorial
import json

P = 21
M = Q(3179, 5)
x = 1/M
weights = [1000000000000,307635682070,99440157357,33830929104,12130198529,4591766758,1841625826,787917538,363221652,182310522,100174081,60004059,38660218,26323908,18631379,13532525,9998135,7471468,5627581,4263303,3244319,2478072]
stirling = [[0]*(P+1) for _ in range(P+1)]
stirling[0][0] = 1
for d in range(1, P+1):
    for i in range(1, d+1):
        stirling[d][i] = i*stirling[d-1][i] + stirling[d-1][i-1]
moments = []
for d in range(P+1):
    # Sum for k>=0 first; remove k=0 when d=0, then pay the separator.
    total = sum(stirling[d][i]*factorial(i)*x**i/(1-x)**(i+1)
                for i in range(d+1))
    moments.append(x*(total-int(d==0)))
matrix = [[comb(P-i, j)*moments[P-i-j] if j<=P-i else 0
           for j in range(P+1)] for i in range(P+1)]
ratios = [sum(row[j]*weights[j] for j in range(P+1))/weights[i]
          for i,row in enumerate(matrix)]
assert max(ratios) < Q(9999, 10000)
# Prove log M < 6.45489 with the positive exponential Taylor sum.
s = Q(645489, 100000)
term = 1
total = 1
for i in range(1, 62):
    term = term*s/i
    total += term
assert total > M
assert Q(3408,1000)*s-P < Q(9983,10000)
assert Q(34,10)*s-P < Q(947,1000)
print(json.dumps({"power":P,"base":str(M),"weights":weights,
                  "maximum_row":ratios.index(max(ratios)),
                  "worst_ratio_numerator":max(ratios).numerator,
                  "worst_ratio_denominator":max(ratios).denominator,
                  "contraction_upper":"9999/10000",
                  "log_base_upper":str(s),
                  "exponent_at_3_408_upper":"9983/10000",
                  "exponent_at_3_4_upper":"947/1000"}, indent=2))
