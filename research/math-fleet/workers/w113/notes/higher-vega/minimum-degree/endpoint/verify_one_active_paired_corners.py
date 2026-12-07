"""Exact scalar and corner-incidence replay for the paired-corner half constructions."""
import json
from fractions import Fraction as F
from itertools import product

ONE = F(1)
SIXTH = ONE / 6


def costs(J, u, delta):
    e = J/2
    r = SIXTH-e
    T = SIXTH-u
    h = F(1, 3)-T-J
    D = 2*u
    x = SIXTH+u-e
    C = e*T+r*(F(1, 12)+u/2+e)
    H = e*x+r*(2*e-2*u+(x+2*u)/2)
    for lam in [e+delta, e-delta]:
        k = J-lam
        assert T+(k+h)+2*lam+(SIXTH-lam) == F(1, 2)
        col = T*lam+(SIXTH-lam)*(D+T-h/2)
        assert col == F(1,72)+J/12+u/12+lam*(F(1,12)-J/2-3*u/2)
        assert col == C+(lam-e)*(F(1,12)-e-3*u/2)
        assert col <= C+delta/12
        assert col <= F(1,72)+5*J/24-5*J*J/4
    row = ((e+delta)*(x+delta)+(e-delta)*(x-delta))/2
    row += r*(T-h+(x+delta+D)/2)+delta*(T+x-delta)/2
    assert row == H+delta*(F(1,4)-e)+delta**2/2
    assert H-C == (SIXTH-3*e)*(e/2-u)
    peak = F(1,72)+7*e/24-7*e**2/4
    assert min(C,H) <= peak
    assert min(C+delta/12,row) <= peak+delta*(F(1,4)-e)+delta**2/2
    if u == 0:
        lam = e-delta
        bound = T*lam+(SIXTH-lam)*(D+T-h/2)
        assert bound == F(1,72)+J/12+lam*(F(1,12)-J/2)
        assert bound <= F(1,72)+J/8-J**2/4


def main():
    from verify_one_active_sign_halves import allowed
    for k in [1,2]:
        other = 3-k
        corners = [side+str(other) for side in 'AB']
        assert not allowed(*corners)
        assert all(not allowed(c,'X0') and not allowed(c,'X'+str(k)) for c in corners)
        for side in 'AB':
            assert sum(allowed(side+'0',c) for c in corners) == 1
    for side in 'AB':
        corners = [side+'1', side+'2']
        assert not allowed(*corners) and all(not allowed(side+'0',c) for c in corners)
        for k in [1,2]:
            assert sum(allowed('X'+str(k),c) for c in corners) == 1
    for j, v, d in product(range(9), repeat=3):
        J = F(j,144)
        costs(J, J*v/16, J*d/16)
    # Scaled threshold polynomial minus the specified tiny root's defining square.
    for i in range(10):
        z = F(i,180)
        assert 72000*(F(1,50)-(F(1,72)+5*z/24-5*z*z/4)) == (25-300*z)**2-185
        assert 100800*(F(1,50)-(F(1,72)+7*z/48-7*z*z/16)) == (35-210*z)**2-609
        assert 14400*(F(1,50)-(F(1,72)+z/8-z*z/4)) == (15-60*z)**2-137
    print(json.dumps({'fraction_checks':729,'energy_threshold':'1/50',
        'unequal_passive_J':'(25-sqrt(185))/300',
        'equal_passive_J':'(35-sqrt(609))/210',
        'T_one_sixth_J':'(15-sqrt(137))/60'}, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
