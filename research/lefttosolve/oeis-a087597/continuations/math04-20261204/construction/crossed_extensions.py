"""Check exact crossed transfers; test an output coefficient only after the square test."""
import json
from math import isqrt
from extension_check import adjacent_difference, triangular_index


def roots(m):
    x, y = isqrt(8*m + 1), isqrt(8*adjacent_difference(m) + 1)
    assert x*x == 8*m + 1 and y*y == 8*adjacent_difference(m) + 1
    return x, y


def iterate(m, u, v, s, t, h):
    x, y = roots(m)
    for step in range(1, 5):
        q = 10**(len(str(m)) + h)
        xp, yp = 4*u*q*y + s*x, 4*v*q*x + t*y
        candidate = (xp*xp - 1)//8
        if 8*adjacent_difference(candidate) + 1 != yp*yp:
            return step - 1
        m, x, y = candidate, xp, yp
    return 4


def run(max_u=4096):
    seeds = [0]
    for i in range(1, 200001):
        m = i*(i+1)//2
        if triangular_index(adjacent_difference(m)) is not None:
            seeds.append(m)
    counts = {h:{'attempts':0,'triangular':0,'crossed':0} for h in (-1,0,1)}
    rows = []
    accidental = []
    for m in seeds:
        x, y = roots(m)
        for h, tally in counts.items():
            if len(str(m)) + h < 1:
                continue
            q = 10**(len(str(m)) + h)
            for u in range(1, max_u+1):
                for s in (-1, 1):
                    xx = 4*u*q*y + s*x
                    mnext = (xx*xx-1)//8
                    if mnext <= m:
                        continue
                    tally['attempts'] += 1
                    n = 8*adjacent_difference(mnext) + 1
                    yy = isqrt(n)
                    if yy*yy != n:
                        continue
                    tally['triangular'] += 1
                    accidental.append((m,h,u,s,mnext,yy))
                    for t in (-1, 1):
                        v, extra = divmod(yy-t*y, 4*q*x)
                        if extra or v<1:
                            continue
                        tally['crossed'] += 1
                        steps = iterate(m,u,v,s,t,h)
                        rows.append(dict(start=m,next=mnext,width_offset=h,u=u,v=v,
                                         input_sign=s,output_sign=t,consecutive=steps))
    return dict(input_index_max=200000,source_solutions=len(seeds),max_u=max_u,
                all_positive_v_tested_by_divisibility=True,by_width_offset=counts,
                hits=rows,triangular_outputs=accidental)


if __name__ == '__main__':
    print(json.dumps(run(), indent=2))
