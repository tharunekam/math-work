"""Verify the numerical contradiction in the nine-point spacing bound with rationals."""
from fractions import Fraction as F
import json

n = 9
eta = F(1, 20_000_000)
delta = F(1, 2_000_000)
e = delta + eta
root_bound = F(3, 4000)
assert root_bound * root_bound >= e and F(1,4)-3*eta/2 > F(1,5)
tv = 3*F(22, 7)  # 3*pi is strictly smaller.
w = [F(0), 2*e] + [2*j*(root_bound+(10*j-9)*e) for j in range(2,n)]
error = 2*tv*sum((n-j)*(w[j]+w[j-1]+eta) for j in range(1,n))
upper = n - 2*n*(n-1)/tv + error
assert upper < -F(3,4)
print(json.dumps({'points':n,'delta':str(delta),'eta_upper':str(eta),
                  'w1_bounds':[str(x) for x in w],'weighted_error_upper':str(error),
                  'squared_norm_expectation_upper':str(upper)},indent=2))
