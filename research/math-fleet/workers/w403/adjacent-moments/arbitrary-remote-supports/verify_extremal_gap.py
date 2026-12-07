"""Independent elementary-symmetric evaluation and four-way bit lifts."""
import json


def check(precision):
    bound = 1 << (precision + 3)

    def elementary(mask):
        row = [1]
        for exponent in mask:
            previous = row
            row = [0] * (len(previous) + 1)
            for index, value in enumerate(previous):
                row[index] = (row[index] + value) % bound
                row[index + 1] = (row[index + 1] + (value << exponent)) % bound
        return row

    def value(order, coefficients):
        factorial = 1
        total = 0
        for index, coefficient in enumerate(coefficients):
            total = (total + factorial * coefficient) % bound
            factorial = (factorial * (order + index)) % bound
        return total

    ordinary, exceptional = [], []
    for exponent in range(1, precision + 1):
        matches = []
        for c in (ordinary, ordinary + [exponent]):
            ec = elementary(c)
            for b in (exceptional, exceptional + [exponent]):
                eb = elementary(b)
                if ((value(1, ec) - value(3, eb)) % (1 << (exponent + 1)) == 0 and
                    (value(2, ec) + 3 * value(4, eb)) % (1 << (exponent + 2)) == 0):
                    matches.append((c, b))
        assert len(matches) == 1
        ordinary, exceptional = matches[0]

    orientations = []
    for small, large in ((ordinary, exceptional), (exceptional, ordinary)):
        es, el = elementary(small), elementary(large)

        def residual(gap):
            return value(gap - 1, el) - (gap - 1) * value(-1, es) * value(gap, el)

        roots = [0]
        samples = {}
        for n in range(1, precision + 1):
            modulus = 1 << n
            roots = [g for r in roots for g in (r, r + modulus // 2) if residual(g) % modulus == 0]
            assert len(roots) == 1
            if n in (3, 4, 8, 16, 32, 64, 128):
                samples[str(n)] = str(roots[0])
        assert [g for g in range(1 << 12) if residual(g) % (1 << 12) == 0] == [roots[0] % (1 << 12)]
        orientations.append(samples)
    return dict(precision=precision, ordinary=ordinary, exceptional=exceptional, orientations=orientations)


if __name__ == "__main__":
    print(json.dumps(check(128), indent=2))
