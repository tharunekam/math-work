"""Check the stage-minimum exponential decomposition against the actual recurrence."""
from fractions import Fraction as Q
from math import comb, factorial
import json


def physical(m, n, k, u):
    z = Q(m * n, k) * u
    old = [Q(1)]
    for i in range(1, k + 1):
        height = n - k + i
        row = []
        for j in range(i):
            rhs = height * old[j]
            if j:
                rhs += (m - j) * ((i - j + 1) * z * row[j - 1] + height * old[j - 1])
            row.append(rhs / ((m - j) * height - (i - j) * z))
        row.append(old[-1] + z * row[-1] / height)
        old = row
    return old[-1]


def one_row(m, n, k, i, s, u):
    """Yield final r, probability, true transform, residual transform, atom, max residual length."""
    nu = m - i
    scale = Q(m * n, k * (n - k + i))
    b = scale / (nu + 1)
    prob, value = Q(1), Q(1)
    for h in range(s + 1, 0, -1):
        a = scale * h / (nu + h)
        holding = 1 / (1 - a * u)
        erase = b / a
        previous = s + 1 - h
        for r, exit_prob in ((h, Q(nu, nu + h)), (0, Q(1, nu + 1) if h == 1 else Q(0))):
            if exit_prob:
                yield (r, prob * exit_prob, value * holding,
                       value * (erase + (1 - erase) * holding),
                       erase if previous == 0 else Q(0), previous + int(erase < 1))
        prob *= Q(h, nu + h)
        value *= holding


def check_board(m, n, k, u):
    state = {0: (Q(1), Q(1), Q(1), 0)}
    removed = Q(1)
    falling = 1
    for i in range(1, k + 1):
        nxt = {}
        for s, (tru, residual, atom, max_len) in state.items():
            for r, p, x, y, a, length in one_row(m, n, k, i, s, u):
                t0, r0, a0, l0 = nxt.get(r, (Q(0), Q(0), Q(0), -1))
                nxt[r] = (t0 + p * tru * x, r0 + p * residual * y,
                          a0 + p * atom * a, max(l0, max_len + length))
        state = nxt
        falling *= m - i + 1
        removed /= 1 - Q(m * n, k * (n - k + i) * (m - i + 1)) * u
        for r, (true, res, atom, _) in state.items():
            binomial = 1 if r == 0 else comb(m - i + r - 1, r)
            assert atom == Q(binomial, falling) and true == removed * res
        assert sum(x[2] for x in state.values()) == Q(1, factorial(i))
    assert max(x[3] for x in state.values()) <= max(0, 2*k-3)
    assert sum(x[0] for x in state.values()) == physical(m, n, k, u)


if __name__ == "__main__":
    boards = checks = 0
    for k in range(1, 9):
        for m in sorted({k, k+1, k+3, 2*k+5}):
            for n in sorted({k, k+1, k+5, 3*k+1}):
                boards += 1
                for u in [Q(-2), Q(0), Q(1, 2), Q(4, 5)]:
                    check_board(m, n, k, u)
                    checks += 1
    print(json.dumps(dict(ranks=list(range(1,9)), boards=boards, rational_checks=checks,
                          properties=["published recurrence", "each endpoint deconvolution",
                                      "all intermediate endpoint atoms", "uniform atom 1/i!",
                                      "residual length bound"], passed=True), indent=2))
