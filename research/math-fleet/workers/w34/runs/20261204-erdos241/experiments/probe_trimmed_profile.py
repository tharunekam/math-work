"""Numerical diagnostic for the pointwise ordered R4 cap at White saturation.

Uses a rounded 13-term truncation of Rechnitzer's Appendix B coefficients.
This replay uses ordinary floating point and does not certify the optimizer.
"""
import json
import math

import numpy as np
from scipy.integrate import cumulative_trapezoid
from scipy.special import jv, spence

ENERGY = 0.574639607151519592727
COEF = np.array([
    .9860206557159394456, .0148977048908150134, -.00100205147026116186,
    .00009204407950297445, -.00000922274904509773, .000000962482937776952,
    -.000000103082546671124, .00000001125442999323, -.0000000012475268883445,
    .000000000139998357065, -.0000000000158710825178, .000000000001814579367,
    -.000000000000208959364,
])
COEF[-1] += 1 - COEF.sum()


def fourier(n):
    k = np.arange(1, n // 2 + 1)
    x = np.pi * k / 4
    values = COEF[0] * jv(0, x)
    for j, a_j in enumerate(COEF[1:], 1):
        values += a_j * math.factorial(j) * (2/x)**j * jv(j, x)
    return k, values


def cosine_series(y):
    y = y % 1
    return np.pi**2 * (y*y - y + 1/6)


def sine_series(y):
    return spence(1 - np.exp(2j * np.pi * (y % 1))).imag


def pair_residual(n, k, values):
    s = np.arange(n // 2 + 1) * 4 / n
    y = s / 4
    # Extract and sum the leading cos^4/k^2 term over the full series.
    rem = values**4 - 64*COEF[0]**4/np.pi**4 * np.cos(np.pi*(k % 8)/4 - np.pi/4)**4/k**2
    spec = np.r_[1., rem]
    spec[-1] *= 2
    c, sn = cosine_series, sine_series
    lead = 4*COEF[0]**4/np.pi**4 * (
        3*c(y) + 2*(sn(.25+y)+sn(.25-y)) - (c(.5+y)+c(.5-y))/2
    )
    h = np.fft.irfft(spec, n=n)[:len(s)] * n/4 + lead
    # x=cos(theta)/2. Under the arcsine component theta is uniform on [0,pi].
    theta = np.linspace(0, np.pi, 2**19+1)
    density = np.zeros_like(theta)
    for j, a_j in enumerate(COEF):
        density += a_j * 4**j/math.comb(2*j, j) * np.sin(theta)**(2*j)/np.pi
    pgrid = cumulative_trapezoid(density, theta, initial=0)
    tgrid = cumulative_trapezoid(np.cos(theta)*density, theta, initial=0)
    p = h / ENERGY
    residual = 2*np.interp(np.clip(p, 0, 1), pgrid, tgrid) - s*p
    return {
        "grid_size": len(s), "k4_zero": float(h[0]),
        "minimum_trimmed_residual_on_1e-4_to_1.995": float(residual[(s>=1e-4)&(s<=1.995)].min()),
        "trimmed_residual_at_s": {
            str(ss): float(residual[round(ss*n/4)]) for ss in (.001, .1, .5, 1., 1.75, 1.995)
        },
    }


def outer_profile(n, values):
    k = np.arange(n // 2 + 1)
    spec = np.r_[1., values[:n//2]**3] * (1 - k/(n//2+1))
    spec[-1] *= 2
    s = 4*np.arange(n)/n
    h = np.fft.irfft(spec, n=n)*n/4
    outer = (s >= .5) & (s <= 1.5)
    peak = np.argmax(h[outer])
    return {
        "n": n, "maximum_at": float(s[outer][peak]), "maximum": float(h[outer][peak]),
        "center": float(h[0]), "at_x": {str(x): float(h[round(x*n/4)]) for x in (.51, .75, 1.)},
    }


def main():
    n = 2**20
    k, values = fourier(n)
    print(json.dumps({
        "method": "ordinary floating-point diagnostic with 13 rounded coefficients",
        "endpoint_cusp_minus_half_energy": 3*COEF[0]**4/np.pi**2 - ENERGY/2,
        "quartic": pair_residual(n, k, values),
        "outer_signed_density_fejer": [outer_profile(2**power, values) for power in (16,18,20)],
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
