"""Exact finite-strip test for the particular six-return energy witness.

Bit 0 of w is the center; bits 1..d are genuine eastern cells. At each
step the bit at d+1 is free. No finite-strip path is a full-seed claim.
"""
import hashlib
import json
from functools import cache
from pathlib import Path

from origin_reachability_v2 import AGE, TARGET, f, jp

HERE = Path(__file__).parent


def certify(d):
    mask = (1 << (d + 1)) - 1
    layer = {(0, 1): 0}
    peak, remaining, failure = 1, {}, None
    for k in range(1, AGE + 19):
        left = AGE - k
        @cache
        def accepts(x):
            return left < 0 or jp(x, left) == TARGET >> left
        out = {}
        for (x, w), control in layer.items():
            nx = f(x, w & 1)
            if not accepts(nx):
                continue
            for a in (0, 1):
                nw = (((w << 1) | (x & 1)) ^ (w | ((w >> 1) | (a << d)))) & mask
                if k >= AGE and (nw & 1) != int(k % 2 == 0):
                    continue
                out.setdefault((nx, nw), control | (a << (k - 1)))
        layer = out
        peak = max(peak, len(layer))
        if k >= AGE:
            remaining[k] = len(layer)
        if not layer:
            failure = k
            break
    result = dict(east_cells=d, first_empty_age=failure, peak_states=peak,
                  terminal_layer_counts=remaining)
    if not failure:
        control = next(iter(layer.values()))
        # Independent direct simulation on a set of integer cell positions.
        black = {0}
        centers = [1]
        left120 = None
        for t in range(AGE + 18):
            row = black | ({d + 1} if (control >> t) & 1 else set())
            black = {p for p in range(-t - 1, d + 1)
                     if (p - 1 in row) ^ ((p in row) or (p + 1 in row))}
            centers.append(int(0 in black))
            if t + 1 == AGE:
                left120 = sum(1 << (-p - 1) for p in black if p < 0)
        assert left120 == TARGET and centers[AGE:] == [int(t % 2 == 0) for t in range(AGE, AGE + 19)]
        result.update(outer_driver_hex_lsb_first=hex(control), outer_driver_length=AGE+18,
                      center_word=''.join(map(str, centers)), direct_cell_replay=True)
    return result


def main():
    oldword = list(map(int, json.loads((HERE / 'ORIGIN-WITNESS-CERTIFICATE-v1.json').read_text())['center_word']))
    allowed = {0}
    x, exceptional = 0, []
    for t, (c, nc) in enumerate(zip(oldword, oldword[1:])):
        compatible = {b for b in allowed if (x & 1) ^ (c | b) == nc}
        successors = {c ^ (b | e) for b in compatible for e in (0, 1)}
        if 6 <= t <= 8:
            exceptional.append(dict(age=t,center=c,west_low=x&1,next_center=nc,
                                    prior_east=sorted(allowed),compatible_east=sorted(compatible),
                                    next_east=sorted(successors)))
        if not successors:
            assert t == 8
            break
        allowed, x = successors, f(x, c)
    actual_row, early = {0}, []
    for k in range(10):
        actual_left = sum(1 << (-p-1) for p in actual_row if p < 0)
        predicted = jp(actual_left, AGE-k)
        early.append(dict(age=k, west=actual_left, center=int(0 in actual_row),
                          forced_high=predicted, witness_high=TARGET>>(AGE-k)))
        actual_row = {p for p in range(-k-1,k+2)
                      if (p-1 in actual_row) ^ ((p in actual_row) or (p+1 in actual_row))}
    assert all(e['forced_high'] == e['witness_high'] for e in early[:9])
    assert (early[9]['west'],early[9]['forced_high'],early[9]['witness_high']) == (445,401,400)
    cert = dict(target_integer=str(TARGET), target_age=AGE,
                target_centers='black at ages 120,122,...,138; white in between',
                oldword_one_east_failure=exceptional, actual_origin_high_prefix=early,
                strips=[certify(d) for d in (1,2,3,4,5,6,7,8)],
                interpretation='Positive strip certificates have free outer wall. Negative results use exhaustive reachable layers and exact high-prefix transport; they concern this one 120-bit witness only.')
    path = HERE/'strip-origin-certificate-v1.json'
    path.write_text(json.dumps(cert,indent=2)+'\n')
    print(path.name, hashlib.sha256(path.read_bytes()).hexdigest())


if __name__ == '__main__':
    main()
