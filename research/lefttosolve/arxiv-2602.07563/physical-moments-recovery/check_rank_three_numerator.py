"""Derive the physical rank-three transform from the exact triangular recurrence."""
from sympy import cancel, factor, symbols

m, n, t = symbols("m n t")
entry = {(0, 0): 1}
for i in range(1, 4):
    for j in range(i + 1):
        right = entry.get((i - 1, j), 0) / (m - j)
        right += entry.get((i - 1, j - 1), 0)
        right += (i - j + 1) * t * entry.get((i, j - 1), 0) / (n - 3 + i)
        normalizer = 1 - (i - j) * t / ((m - j) * (n - 3 + i))
        entry[i, j] = cancel(right / normalizer)

janson = (m*n - 2*t) * ((m - 1)*n - t) * (m*(n - 1) - t)
numerator = janson - t**2
denominator = ((m*n-3*t) * ((m-1)*n-2*t) * (m*(n-1)-2*t)
               * ((m-2)*n-t) * ((m-1)*(n-1)-t) * (m*(n-2)-t))
constant = factor(denominator.subs(t, 0) / numerator.subs(t, 0))
assert cancel(entry[3, 3] - constant * numerator / denominator) == 0
print(f"Symbolic recurrence verifies F = ({constant}) (P_J - t^2)/Q for every m,n as a rational identity.")
print("The cubic coefficient of P_J and of P is exactly", numerator.expand().coeff(t, 3))

# Wästlund compares the perturbation t² against the factored cubic on |t| = xn m.
# After applying the reverse triangle inequality the two ratios simplify exactly.
from sympy import Rational
for x, factored, minimum, side in [
    (Rational(7,18), 2*(11*m-18)*(11*n-18)/441, Rational(50,49), 3),
    (Rational(5,12), (7*m-12)*(7*n-12)/150, Rational(128,75), 4),
]:
    assert cancel(janson.subs(t, x*m*n) / (x*m*n)**2 - factored) == 0
    assert factored.subs({m: side, n: side}) == minimum > 1
    print(f"At x={x} the factored ratio is {factor(factored)}, bounded below by {minimum} for both sides at least {side}.")

# Exact numerator evaluations at every pole type, including common multiplicities.
for pole, value in [
    (m*n/3, (m*n/3)**2*((2*m-3)*(2*n-3)/3-1)),
    ((m-1)*n/2, (m-1)*n**2*((m+1)*n-3*m+1)/4),
    ((m-2)*n, 2*n**2*((4-m)*n-2)),
    ((m-1)*(n-1), (m-1)*(n-1)*(-2*m*n+3*m+3*n-3)),
]:
    assert cancel(numerator.subs(t, pole) - value) == 0
    print("Pole evaluation:", pole, "=>", factor(value))
