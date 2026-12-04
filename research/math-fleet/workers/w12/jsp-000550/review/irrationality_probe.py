"""Numerical feasibility probe, not a proof certificate or exhaustive literature bound.

Voutier, arXiv:2111.01044v3, Theorems 2.1/2.2 and Table 1 (n=5).
Only the explicitly stated finite family of rational rescalings is searched.
"""
import hashlib
import json
import math
from pathlib import Path
import mpmath as mp

mp.mp.dps = 80
D = mp.exp(mp.mpf('1.348'))
rows = []
for rn, rd in [(2, 1), (3, 1), (4, 1), (6, 1), (12, 1), (3, 2), (4, 3)]:
    best = None
    for t in range(1, 5):
        alpha = mp.root(mp.mpf(rn)**t / rd**t, 5)
        for q in range(1, 501):
            p0 = int(mp.floor(alpha*q))
            for p in (p0, p0+1):
                if p <= 0:
                    continue
                a, b = rn**t*q**5, rd**t*p**5
                g = math.gcd(a, b)
                a, b = a//g, b//g
                if a == b:
                    continue
                if a < b:
                    a, b = b, a
                diff, valuation = a-b, 0
                while diff % 5 == 0:
                    valuation += 1
                    diff //= 5
                N = mp.power(5, min(mp.mpf(valuation), mp.mpf(5)/4))
                total = mp.sqrt(a) + mp.sqrt(b)
                E = N/D * (total/(a-b))**2
                if E <= 1:
                    continue
                Q = D/N * total**2
                mu = 1 + mp.log(Q)/mp.log(E)
                if best is None or mu < best[0]:
                    best = (mu, a, b, t, p, q, E)
    rows.append(dict(ratio=f'{rn}/{rd}', best_in_tested_family={
        'mu_approx': mp.nstr(best[0], 30), 'a': best[1], 'b': best[2],
        'power_t': best[3], 'p': best[4], 'q': best[5],
        'E_approx': mp.nstr(best[6], 30)}))
print(json.dumps(dict(scope='Numerical route feasibility only; no new exclusion theorem',
    primary_source='https://arxiv.org/pdf/2111.01044',
    formula='E=N/(D*(sqrt(a)-sqrt(b))^2), Q=D*(sqrt(a)+sqrt(b))^2/N, mu=1+log(Q)/log(E)',
    log_D='1.348', rescaling_denominator_cap=500, powers=[1, 2, 3, 4],
    precision_decimal_digits=80,
    source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), rows=rows), indent=2))
