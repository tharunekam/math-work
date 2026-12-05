#!/usr/bin/env python3
"""Replay the 250,000 threshold over the rationals and validate its isolated source overlay."""
import hashlib
import json
from fractions import Fraction as Q
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
WEIGHTS = (427,378,312,238,165,102,53,20,4,0)
MAGNITUDES = tuple(map(Q, ("697.59","598.47","477.75","350.92","233.37","136.46","65.34","22.28","4")))
H = Q(1,500000)
E = Q(1,10000)+H
C = Q(7,12)
CAP = Q(760697,50000)


def blob(path):
    b = path.read_bytes()
    return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\x00"+b).hexdigest()


def lag_budget(j, alpha):
    if j == 1:
        return 2*E
    span = j+Q(1,2)-C
    left = E+sum(C*h*alpha/(Q(h,2)-H) for h in range(2,j+1))
    height = (E-alpha)/(C-Q(1,2)-E)-E+sum(h*alpha/(Q(h,2)-H-C) for h in range(2,j+1))
    assert height >= 0
    return 2*(left+span*height)


def summary(x):
    return {"fraction": str(x), "decimal": format(float(x), ".12f")}


def main():
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", type=Path, default=HERE.parent,
                        help="directory containing the four exact baseline Lean sources")
    args = parser.parse_args()
    manifest = json.loads((HERE/"source-manifest.json").read_text())
    patch = (HERE/"spacing-250000.patch").resolve()
    with tempfile.TemporaryDirectory() as d:
        temp = Path(d)
        subprocess.run(["git","init","--quiet",d], check=True)
        for name, hashes in manifest.items():
            assert blob(args.baseline/name) == hashes["baseline"], name
            shutil.copy2(args.baseline/name, temp/name)
        subprocess.run(["git","apply","--check",str(patch)], cwd=temp, check=True)
        subprocess.run(["git","apply",str(patch)], cwd=temp, check=True)
        for name, hashes in manifest.items():
            assert blob(temp/name) == hashes["overlay"], name
        subprocess.run(["git","apply","--reverse","--check",str(patch)], cwd=temp, check=True)
    assert all(z*z >= a*a+a*b+b*b for z,a,b in zip(MAGNITUDES,WEIGHTS,WEIGHTS[1:]))
    points = [sum(z*lag_budget(j,alpha) for j,z in enumerate(MAGNITUDES,1)) for alpha in (0,E)]
    assert max(points) < CAP
    # The nine-lag envelope is affine in the common alpha, so its maximum is an endpoint.
    for i in range(1,64):
        mix = Q(i,64)
        value = sum(z*lag_budget(j,mix*E) for j,z in enumerate(MAGNITUDES,1))
        assert value == (1-mix)*points[0]+mix*points[1]
    def score(weighted):
        return 446-2*Q(433,250)/Q(176,21)*sum(WEIGHTS)+2*Q(176,21)*weighted
    assert score(CAP) == -Q(2001413,1650000)
    assert score(max(points)) < -Q(12129,10000)
    assert 1/(2*H) == 250000
    print(json.dumps({
        "alpha_endpoints": list(map(summary,points)), "common_alpha_affinity_probes":63,
        "cap":str(CAP), "score_with_cap":summary(score(CAP)),
        "score_at_larger_endpoint":summary(score(max(points))),
        "half_width":str(H), "excess":str(E), "minimum_mean":250000,
        "square_margins_checked":len(MAGNITUDES), "source_overlays_checked":len(manifest),
        "patch":blob(patch), "source_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
