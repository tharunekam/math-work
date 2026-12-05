"""Cross-check the isolated frame signs and every orbit's real conjugate count with SymPy."""
import argparse
import json
from pathlib import Path
from sympy import Poly, QQ, Rational, Symbol, oo

x = Symbol("x")


def poly(coefficients):
    return Poly.from_list([Rational(c) for c in reversed(coefficients)], x, domain=QQ)


def verify(frames_file, signs_file):
    data = json.loads(frames_file.read_text())
    result = json.loads(signs_file.read_text())
    assert len(data["frames"]) == len(result["frame_intervals"])
    assert len(data["orbit_frames"]) == len(result["orbit_signatures"])
    checked_signs = []
    for original, record in zip(data["frames"], result["frame_intervals"], strict=True):
        f, h = poly(original["F"]), poly(original["H"])
        bounds = record["intervals"]
        assert f.degree() == record["degree"] and f.gcd(f.diff()).degree() == 0
        assert len(bounds) == f.count_roots(-oo, oo)
        signs = []
        previous = -oo
        for interval in bounds:
            a, b = Rational(interval["low"]), Rational(interval["high"])
            assert previous <= a < b and f.eval(a) and f.eval(b) and h.eval(a) and h.eval(b)
            assert f.count_roots(a, b) == 1 and h.count_roots(a, b) == 0
            s = 1 if h.eval((a+b)/2) > 0 else -1
            assert s == interval["sign"]
            signs.append(s)
            previous = b
        checked_signs.append((f.degree(), signs))
    by_sites = {}
    for original, record in zip(data["orbit_frames"], result["orbit_signatures"], strict=True):
        n, pattern, orbit, frame, scalar = original
        assert [n, pattern, orbit, frame] == [record[k] for k in ("sites","pattern","orbit","frame")]
        degree, signs = checked_signs[frame]
        scalar = int(scalar)
        assert scalar
        counts = dict(orbits=1, degree=degree, positive=sum(s*scalar>0 for s in signs),
                      indefinite=sum(s*scalar<0 for s in signs), nonreal=degree-len(signs))
        assert all(counts[k] == record[k] for k in ("positive","indefinite","nonreal"))
        cum = by_sites.setdefault(str(n), dict.fromkeys(counts, 0))
        for k,v in counts.items():
            cum[k] += v
    assert by_sites == result["by_sites"]
    assert result["distinct_moduli"] == len({tuple(a["F"]) for a in data["frames"]})
    assert result["distinct_primitive_frames"] == len(checked_signs)
    print(json.dumps(by_sites, sort_keys=True))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("frames", type=Path)
    parser.add_argument("signs", type=Path)
    args = parser.parse_args()
    verify(args.frames, args.signs)
