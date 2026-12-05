"""Exact finite replay of the single-seed patterns and the seven-cell ring example."""
import argparse
import json

def update(mask):
    # Bit j in row t stands for position j-t. In row t+1 the origin is one bit farther right.
    return (mask << 2) ^ ((mask << 1) | mask)

def digits_left(mask, center):
    return [int(b) for b in format(mask & (2*center-1), "b").zfill(center.bit_length())]

def parity_mass(bits):
    return sum(bits[::2])-sum(bits[1::2])

def run(limit, audit):
    mask = center = 1
    black = black_right = flux = 0
    rows = []
    for t in range(limit):
        b = int(bool(mask & center))
        right = int(bool(mask & (center << 1)))
        if t < audit:
            bits = digits_left(mask, center)
            a100 = a11 = 0
            for j in range(t+2):
                s = 1 if j % 2 == 0 else -1
                left = bits[j+1] if j+1 < len(bits) else 0
                middle = bits[j] if j < len(bits) else 0
                r = bits[j-1] if j else right
                a100 += s * left * (1-middle) * (1-r)
                a11 += s * middle * r
            q = parity_mass(bits)
        mask = update(mask)
        center <<= 1
        black += b
        black_right += right
        if t < audit:
            q_next = parity_mass(digits_left(mask, center))
            change = 2*a100-a11
            assert b-right == q-q_next+change
            flux += change
            assert flux == black-black_right+q_next-1
        n = t+1
        if n & (n-1) == 0:
            qn = parity_mass(digits_left(mask, center))
            rows.append(dict(n=n, center_signed=2*black-n,
                             right_signed=2*black_right-n, left_alternating_ones=qn,
                             center_black=black, spatial_activity_sum=black-black_right+qn-1))
    return rows

def ring_check():
    rows = [1, 67, 100, 63]
    def bit(r, i):
        return (r >> (i % 7)) & 1
    def step(r):
        return sum((bit(r,i-1) ^ (bit(r,i) | bit(r,i+1))) << i for i in range(7))
    assert list(map(step,rows)) == rows[1:]+rows[:1]
    assert [sum(bit(r,i) for r in rows) for i in range(7)] == [3,2,2,1,1,2,2]
    def e(r,i):
        return 0 if bit(r,i) or bit(r,i+1) else 2*bit(r,i-1)-1
    assert [e(r,0)-e(r,-1) for r in rows] == [0,0,1,0]

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--limit", type=int, default=131072)
    parser.add_argument("--audit", type=int, default=2048)
    args = parser.parse_args()
    if not 0 <= args.audit <= args.limit:
        parser.error("Use 0 <= audit <= limit.")
    ring_check()
    print(json.dumps(run(args.limit,args.audit),indent=2))
