"""Exact unrestricted Rule 30 return-section truth tables and lag-spacing checks."""
import argparse
import json

def repeated_mask(first, period, width):
    value = first
    for _ in range(width - period):
        value |= value << (1 << period)
        period += 1
    return value

def count(width):
    cases = 1 << width
    mask = (1 << cases) - 1
    right = [repeated_mask(((1 << (1 << j)) - 1) << (1 << j), j + 1, width)
             for j in range(width)] + [0]
    left = [0] * (width + 1)
    weights = [0]
    for t in range(1, width + 1):
        left = [left[0]] + [left[i] ^ (left[i - 1] | right[i - 1]) for i in range(1,width+1)]
        right = [right[0]] + [right[i] ^ (left[i] | right[i-1]) for i in range(1,width+1)]
        black = (left[t] & mask).bit_count()
        assert black % (1 << (width - t)) == 0
        weights.append(black >> (width - t))
    checks = 0
    for t in range(width):
        for k in range(1, width - t + 1):
            assert (weights[k] << t) <= ((k+1)*weights[t] << k) + weights[t+k]
            checks += 1
    assert all(v % 2 == 1 for v in weights[1:])
    return {'width':width,'all_inputs':cases,'truth_weights':weights,'exact_lag_comparisons':checks}

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('width',type=int,nargs='?',default=20)
    print(json.dumps(count(parser.parse_args().width),separators=(',',':')))
