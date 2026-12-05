"""Exact digit lifting for four affine relations between triangular indices.

A width k compares k low output digits, so it applies to every input that has
at least k+1 digits. The test uses 2*10^(k+1) as a simultaneous index period.
"""
import json


def triangular(n):
    return n * (n + 1) // 2


def transform(n):
    digits = [int(c) for c in str(n)]
    result = 0
    for left, right in zip(digits, digits[1:]):
        result = 10*result + abs(left-right)
    return result


def audit(multiplier, offset, final_width):
    period = 20
    place = 1
    survivors = list(range(period))
    points = []
    counts = []
    for width in range(final_width + 1):
        # Every true j with an input this short lies below the period, even at width zero.
        for j in survivors:
            n = multiplier*j + offset
            m = triangular(n)
            if len(str(m)) == width+1 and transform(m) == triangular(j):
                points.append([n,j])
        if width == final_width:
            break
        lifted = []
        for r in survivors:
            for digit in range(10):
                j = r + period*digit
                # The proof in INDEX_LINES.md rules out positive multiples of 10 in this family.
                if multiplier == 4 and j % 10 == 0:
                    continue
                n = multiplier*j + offset
                input_pair = triangular(n) // place % 100
                required = triangular(j) // place % 10
                if abs(input_pair % 10 - input_pair // 10) == required:
                    lifted.append(j)
        survivors = lifted
        period *= 10
        place *= 10
        counts.append(len(survivors))
        if not survivors:
            break
    return counts, sorted(points), sorted(survivors)


def main():
    expected = {
        (4,0): (108, [[0,0],[4,1],[8,2],[32,8]]),
        (6,3): (17, [[3,0],[9,1],[33,5]]),
        (2,4): (10, [[6,1],[8,2],[14,5]]),
        (14,10): (194, [[10,0],[66,4],[94,6]]),
    }
    report = {}
    for (d,a),(bound,expected_points) in expected.items():
        counts,points,survivors = audit(d,a,bound)
        assert len(counts) == bound
        assert points == expected_points
        if (d,a) == (2,4):
            assert survivors == [b*5*10**bound-4 for b in range(1,5)]
        else:
            assert not survivors
        report[f"n={d}j+{a}"] = dict(width=bound, survivors=len(survivors),
            counts=counts, solutions=points)
    # Normalized next-digit test in the persistent family. Its period is 40.
    good_s = []
    for s in range(40):
        pair = -(35*s) % 100
        wanted = (-(35*s) // 2) % 10
        if abs(pair//10 - pair%10) == wanted:
            good_s.append(s)
    assert good_s == [0,10,20,30]
    report['persistent_family_lift_residues_mod_40'] = good_s
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
