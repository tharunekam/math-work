"""Outward integer arithmetic for uniform integral bounds on continuous x in [0,1/2]."""

SCALE = 1 << 44
HALF = SCALE // 2
X_BINS = 1024
T_BINS = 1024


def upper_quotient(num, den):
    assert den > 0
    return (num + den - 1) // den


def mul_up(a, b):
    return upper_quotient(a * b, SCALE)


def ratio_up(a, b):
    return upper_quotient(a * SCALE, b)


def check():
    worst = [0.0, 0.0, 0.0]
    for i in range(X_BINS):
        lo = HALF * i // X_BINS
        hi = HALF * (i + 1) // X_BINS
        f_lo = f_hi = g_hi = uf = ufp = ug = 0
        for j in range(T_BINS):
            tl = SCALE * j // T_BINS
            tr = SCALE * (j + 1) // T_BINS
            # Right integral at r = x + t(1/2-x), coordinatewise increasing.
            rl = lo + (HALF - lo) * tl // SCALE
            rr = hi + mul_up(HALF - hi, tr)
            amin, amax = HALF + rl, HALF + rr
            wmax = min(SCALE // 16, mul_up(rr, HALF - rl))
            dmin = amin - 4 * wmax
            assert dmin > 0
            f_lo += SCALE * SCALE // amax
            f_hi += ratio_up(SCALE, amin)
            uf += upper_quotient(wmax * SCALE**2, amin * dmin)
            ufp += upper_quotient(wmax * SCALE**2, dmin**2)
            # Left integral at r = tx.
            rl = lo * tl // SCALE
            rr = mul_up(hi, tr)
            wmax = min(SCALE // 16, mul_up(rr, HALF - rl))
            g_hi += ratio_up(SCALE, SCALE - rr)
            ug += upper_quotient(wmax * SCALE**2, (SCALE - rr)**2)
        f_lo //= T_BINS
        f_hi, g_hi, uf, ufp, ug = [
            upper_quotient(z, T_BINS) for z in (f_hi, g_hi, uf, ufp, ug)
        ]
        sx = ratio_up(HALF - lo, SCALE - hi)
        bg = sx + ug
        ball = g_hi + 4 * bg
        norm = mul_up(f_hi, g_hi + 4 * ug) + 4 * mul_up(uf, ball)
        lip = mul_up(f_hi, ug) + mul_up(ufp, ball) + 4 * mul_up(uf, bg)
        denominator = 4 * mul_up(sx, uf)
        k0 = (HALF - hi) * f_lo // (SCALE - lo)
        # C^2 <= 4/(1+4k0^2). Every assertion is integer-only.
        dsq = SCALE**2 + 4 * k0**2
        assert 4 * norm**2 < 16 * dsq
        assert 4 * lip**2 < dsq
        assert 4 * denominator**2 < dsq
        for t, z in enumerate((norm / 4, lip, denominator)):
            worst[t] = max(worst[t], 2 * z / dsq**0.5)
    print("all continuous bins passed; approximate upper bounds", worst)


if __name__ == "__main__":
    check()
