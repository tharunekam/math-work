"""Exact independent checks of the all-board queue variance estimates."""
from fractions import Fraction as Q
from functools import cache


def moments(k, m, n):
    @cache
    def step(i, q):
        rate = m-i+q
        if rate == 0:
            return Q(0), Q(0)
        price = Q(m*n*q, k*(n-k+i)*rate)
        assert 0 <= price <= 1
        arrivals = step(i+1, q+1) if i < k else (Q(0), Q(0))
        deaths = step(i, q-1) if q else (Q(0), Q(0))
        first, second = [(Q(m-i)*x+q*y)/rate for x, y in zip(arrivals, deaths)]
        return price+first, 2*price**2+2*price*first+second
    first, raw_second = step(1, 1)
    return first, raw_second-first**2


def occupancy(k, m):
    before = [Q(0), Q(1)]
    checked = 0
    for i in range(1, k+1):
        nu = m-i
        mu = sum(q*p for q, p in enumerate(before))
        fact = sum((q-1)*(q-2)*p for q, p in enumerate(before))
        expected_mu = 1+sum(Q(nu+1, m-j+1) for j in range(1, i))
        expected_fact = 2*sum(Q((nu+1)*(nu+2), (m-j+1)*(m-jj+2))
                              for j in range(1, i) for jj in range(j+1, i))
        assert mu == expected_mu and fact == expected_fact
        checked += 1
        if not nu or i == k:
            break
        current = before[:]
        after = [Q(0)]*(len(before)+1)
        for q in reversed(range(len(current))):
            after[q+1] += current[q]*Q(nu, nu+q)
            if q:
                current[q-1] += current[q]*Q(q, nu+q)
        assert sum(after) == 1
        before = after
    return checked


if __name__ == "__main__":
    boards = 0
    occupancies = 0
    for k in range(1, 11):
        for m in range(k, k+6):
            occupancies += occupancy(k, m)
            for n in range(k, k+6):
                mean, var = moments(k, m, n)
                formula = Q(m*n, k)*sum(Q(1, (m-i)*(n-j))
                                        for i in range(k) for j in range(k-i))
                assert mean == formula
                assert Q(k, 8) <= mean**2/(2*k) <= var <= 196*k
                boards += 1
    print(f"{boards} exact mean, conditional lower and uniform upper variance tests passed")
    print(f"{occupancies} one- and two-survivor identities matched forward queue laws")
