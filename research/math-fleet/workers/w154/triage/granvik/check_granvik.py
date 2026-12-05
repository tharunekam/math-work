"""Replay the triangular, overpartition-rank and reduced-form identities."""
from argparse import ArgumentParser
from math import isqrt

def triangle_odd(limit):
    col = [0] * (limit + 1)
    col[1] = 1
    odd = col[:]
    for k in range(2, limit + 1):
        prev = col
        col = [0] * (limit + 1)
        col[k] = k
        for n in range(k + 1, limit + 1):
            col[n] = prev[n - 1] - prev[n - k]
        if k % 2:
            for n in range(k, limit + 1):
                odd[n] += col[n]
    return odd

def rank_difference(limit):
    alpha = [0] * (limit + 1)
    inverse = [1] + [0] * limit
    for h in range(1, limit + 1):
        offset = h * (h + 1) // 2
        if offset > limit:
            break
        for n in range(h, limit + 1):
            inverse[n] -= inverse[n - h]
        row = inverse[:limit - offset + 1]
        for n in range(h, len(row)):
            row[n] -= row[n - h]
        for n, coefficient in enumerate(row):
            alpha[offset + n] += 2 * coefficient
    return alpha

def class_weight(D):
    result = 0
    for a in range(1, isqrt(D // 3) + 1):
        for b in range(-a, a + 1):
            c, r = divmod(D + b*b, 4*a)
            if r or c < a or (b < 0 and (a == -b or a == c)):
                continue
            if a == c and a == b:
                result += 2
            elif a == c and b == 0:
                result += 3
            else:
                result += 6
    return result

def verify(limit):
    S = triangle_odd(limit)
    alpha = rank_difference(limit)
    tau = [0] * (limit + 1)
    R = [0] * (limit + 1)
    three = [0] * (limit + 1)
    for a in range(1, limit + 1):
        for n in range(a, limit + 1, a):
            tau[n] += 1
    for x in range(1, isqrt(limit // 3) + 1):
        for y in range(x, isqrt(limit) + 1):
            for n in range(2*x*y + y*y, limit + 1, x + y):
                R[n] += 1
    squares = [(a*a, 2 if a else 1) for a in range(isqrt(limit) + 1)]
    for x, wx in squares:
        for y, wy in squares:
            if x + y > limit:
                break
            for z, wz in squares:
                if x + y + z > limit:
                    break
                three[x + y + z] += wx * wy * wz
    for n in range(1, limit + 1):
        assert 4*S[n] == 2*tau[n] + alpha[n], ('series', n)
        assert (-1)**(n+1)*3*alpha[n] == 8*class_weight(n) + three[n], ('class formula', n)
        if n % 4 == 2:
            assert class_weight(4*n) == 3*tau[n] + 12*R[n], ('forms', n)
            assert S[n] == -2*R[n], ('representations', n)
        else:
            assert S[n] > 0 if n % 2 else S[n] < 0
    print('Verified through', limit, 'inclusive.')
    print('Zero indices:', [n for n in range(1, limit+1) if S[n] == 0])

if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('limit', type=int, nargs='?', default=1600)
    args = parser.parse_args()
    if args.limit < 1:
        parser.error('limit must be positive')
    verify(args.limit)
