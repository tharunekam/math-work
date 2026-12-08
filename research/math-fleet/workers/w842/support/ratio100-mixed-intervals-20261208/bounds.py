"""Integer upper bounds for the mixed-slot Erickson triangular intervals."""
from fractions import Fraction as F
from math import comb, lcm


# (m,e) denotes m*2**e. Truncation always rounds an upper bound upwards.
BITS = 96


def upper_mantissa(m, e):
    shift = max(0, m.bit_length()-BITS)
    return ((m+(1 << shift)-1) >> shift, e+shift)


def upper_rational(value):
    n, d = value.numerator, value.denominator
    shift = max(0, BITS+d.bit_length()-n.bit_length())
    return upper_mantissa(((n << shift)+d-1)//d, -shift)


def multiply(left, right):
    return upper_mantissa(left[0]*right[0], left[1]+right[1])


def power(value, n):
    out = (1, 0)
    while n:
        if n % 2:
            out = multiply(out, value)
        value = multiply(value, value)
        n //= 2
    return out


def below(bound, target):
    m, e = bound
    return m < target << (-e) if e < 0 else m << e < target


X = F(8,15)
Z6 = 1+((1+X)**6-1)/107
Z7 = 1+((1+X)**7-1)/107
N = F(297,20)


def verify(a, b, first, cutoff, rate):
    alpha = F(a,b)
    p = alpha/N
    assert p < F(1,b) and p < F(1,2)
    assert 6*X*F(99,40)/107/Z7**2 > F(1,20)
    # The growth of (1+w)^q adds at most k/(10q) to the log derivative.
    assert 2*((1+X)**6-1)**2*F(99,40)/107**2 < F(1,10)
    assert 3*alpha*F(895,905) > F(363,362)+F(1,10)

    scale = lcm(10,20,b)
    def exact_power(base, exponent):
        power_scaled = scale*exponent
        assert power_scaled.denominator == 1
        return base**int(power_scaled)
    rate_power = (exact_power(Z6,F(99,10)) * 107**scale *
                  exact_power(1/X,4*alpha) * exact_power(1-p,3*N) *
                  exact_power(p/(1-p),3*alpha))
    assert rate_power < rate**scale
    constant = 100*Z6*(Z7/Z6)**240*107*(1/X)**4/(1-p)**3*((1-p)/p)**3
    assert constant < 3*10**15
    assert 3*10**15*(N*cutoff+1)**3*rate**cutoff < cutoff**2
    assert rate*((N*(cutoff+1)+1)/(N*cutoff+1))**3 < 1

    z = upper_rational(Z6)
    slot = upper_rational(1/X)
    tail = upper_rational(100*(Z7/Z6)**240)
    for k in range(first, cutoff):
        r = a*k//b+1
        m = 297*k//20+60
        upper = multiply(tail, power(z,(99*k+9)//10))
        upper = multiply(upper, power((107,0),k+1))
        upper = multiply(upper, power(slot,4*r))
        assert below(upper, k*k*comb(m,r)**3), (a,b,k)
    return cutoff-first


def triangular(k):
    return k*(k-1)//2


def counts(upper):
    stronger = previous = 0
    for k in range(362, upper+2):
        low = triangular(k-1)
        if low > upper:
            break
        high = min(upper,triangular(k)-1)
        if k%2 == 0 or k%3 == 0:
            continue
        previous_hi = min(high,triangular(k+1)-2*(3*k//4)+1)
        a,b = (9,16) if k<675 else (14,25)
        stronger_hi = min(high,triangular(k+1)-2*(a*k//b)+1)
        stronger += stronger_hi-low+1
        previous += previous_hi-low+1
    return stronger-previous


if __name__ == "__main__":
    short = verify(9,16,362,1600,F(77,80))
    long = verify(14,25,675,2750,F(979,1000))
    print(f"finite orders: {short} and {long}; both rational tails verified")
    print(f"additional targets through 434999 against the PR 564 intervals: {counts(434999)}")
