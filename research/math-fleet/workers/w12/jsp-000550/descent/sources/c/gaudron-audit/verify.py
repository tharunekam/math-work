"""Independent upper bounds in Gaudron (8), (9), (14), (23); rational arithmetic."""
from dataclasses import dataclass
from fractions import Fraction as Q
from math import isqrt
import json


def small_log_upper(x):
    """Upper bound for log x, 1 <= x <= 2, via the positive atanh series."""
    assert 1 <= x <= 2
    u = (Q(x) - 1) / (x + 1)
    n = 24
    partial = sum(u ** (2*j+1) / (2*j+1) for j in range(n))
    tail = u ** (2*n+1) / ((2*n+1) * (1-u*u))
    return 2 * (partial + tail)


def log_upper(x):
    assert x >= 1
    k = x.bit_length()-1
    return k*small_log_upper(2) + small_log_upper(Q(x, 2**k))


@dataclass(frozen=True)
class Bounds:
    label: str
    dimension: int
    factors: int
    degree: int
    branch_diff: int
    theta: int
    faltings: int
    fixed_height: int
    max_norm_sq: int
    log_a: int
    a_int: int
    row_scale: int
    index_digits: int
    b_addend: int
    distance_factor: int
    theta_metric_upper: int
    direction_upper: tuple
    bracket: int
    k_digits_bound: int
    initial_exponent: int
    coefficient_exponent: int


ROWS = [
    Bounds('five:2', 2,7,5,234,10,1500,24,16,42,10000,64,0,1512,400,7,(7,14),18000,3720,3725,1866),
    Bounds('five:3/2',2,8,5,720,12,2000,26,18,40,11000,128,0,2020,32,18,(2,3),22000,4803,4808,2407),
    Bounds('five:4',2,8,5,2610,14,2000,1000,2**20,2**22,11000,2*10**8,0,2050,21000,2**16,(14,28),22000,4843,4849,2600),
    Bounds('five:6',2,9,5,2610,14,2000,1000,2**20,2**22,11000,2*10**8,0,2050,21000,2**16,(14,28),22000,6087,6093,3200),
    Bounds('five:12 (index < 10^31)',2,9,5,2610,14,2000,1000,2**20,2**22,11000,2*10**8,31,2050,21000,2**16,(14,28),24500,6087,6093,3200),
    Bounds('five:12 (index < 10^130)',2,9,5,2610,14,2000,1000,2**20,2**22,11000,2*10**8,130,2050,21000,2**16,(14,28),24500,6087,6093,3200),
    Bounds('six:2;5/2;5;10',1,5,3,270000,4,200,10**6,10**6,10**7,1000,10**11,0,250,8000,10**6,(4,),1750,888,893,500),
]


def audit(row):
    d, n, D = row.dimension, row.factors, row.degree
    g, t = n*d, d
    # Branch integral differences and Thomae power agree at every place.
    coeff = Q(3,2) if d == 2 else Q(1,4)
    theta_bound = coeff * log_upper(row.branch_diff) + d*log_upper(2)
    assert theta_bound < row.theta
    pazuki = 6*2**(2*d)*log_upper(2**(2*d))
    assert 2*(row.theta+pazuki*log_upper(row.theta+2)) < row.faltings
    # e<3, log(e)=1. Gaudron's hbar_F differs from h_F by d*log2/2.
    assert max(row.fixed_height, Q(9*row.max_norm_sq,D)) <= row.log_a
    arith_mean = row.faltings + Q(d,2)*log_upper(2)
    assert 1+D*max(1,log_upper(D),arith_mean,log_upper(row.log_a)) < row.a_int
    # pi<4, so log(pi/2)<log2. The coefficient on log(1+T) is <=1.
    baseline = row.faltings + Q(d,2)*(log_upper(2)+log_upper(n*row.row_scale**2))
    assert baseline < row.b_addend and Q(d,2) <= 1
    # Original row also obeys the coefficient bound, whether divided or not.
    index_log = row.index_digits * log_upper(10)
    assert D*(row.b_addend+2*index_log) + row.a_int <= row.bracket
    # Bound ||2s v||_M without the favorable sqrt(2)||primitive row|| denominator.
    assert 4*row.theta_metric_upper*sum(i*i for i in row.direction_upper) <= row.distance_factor**2
    exponent, remainder = divmod(13*(g+t)**2,t)
    assert remainder == 0
    c_base = 10*(g+t)
    prefactor = row.a_int if t == 1 else isqrt(row.a_int-1)+1
    K = c_base**exponent * prefactor * (1+D*row.a_int*row.log_a)**n
    j = row.k_digits_bound
    assert K < 10**j
    # T=log x in genus two; T=log X in genus one, with X the squared center.
    # At T0=10^h, log(1+T0)<(h+1)log 10. Afterwards the difference increases.
    h = row.initial_exponent
    c = log_upper(row.distance_factor)+index_log
    rhs = c + 10**j*(row.bracket+D*(h+1)*log_upper(10))
    assert rhs < d*10**h and D*10**j < d*10**h
    assert (row.row_scale*10**row.index_digits)**2*(1+10**h)<10**(2*row.coefficient_exponent)
    lower, upper = 0, j
    while lower < upper:
        middle = (lower+upper)//2
        if K < 10**middle:
            upper = middle
        else:
            lower = middle+1
    return dict(case=row.label, D=D, g=g, t=t, product_factors=n,
                c8=[c_base,exponent], multiplier_decimal_digits=upper,
                log_coordinate_below_power_of_ten=h,
                coefficient_below_power_of_ten=row.coefficient_exponent)


if __name__ == '__main__':
    print(json.dumps([audit(row) for row in ROWS],indent=2))
