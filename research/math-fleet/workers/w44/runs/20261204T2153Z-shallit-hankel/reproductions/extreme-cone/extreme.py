"""Complete directed decoding from the marked positions carrying the extreme values."""

import hashlib
import json
from pathlib import Path
import sys


ROOT = Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/"independent-overlap"))
from decoders import language
from small_spans import determinant


def pairs_at_radius(radius):
    words=sorted(language(2*radius+1))
    bad = []
    compatible = 0
    for x in words:
        for y in words:
            if all(a not in "14" or a == b for a,b in zip(x,y)):
                compatible += 1
                if x[radius] != y[radius]:
                    bad.append([x,y])
    return {"radius":radius,"legal_factors":len(words),"pairs":len(words)**2,
            "pairs_respecting_extreme_positions":compatible,"incompatible_centers":bad,
            "factor_set_sha256":hashlib.sha256(("\n".join(words)+"\n").encode()).hexdigest()}


if __name__ == "__main__":
    small,good=map(pairs_at_radius,(13,14))
    assert len(small["incompatible_centers"])==1 and not good["incompatible_centers"]
    out={"threshold_tests":[small,good],"extension":[]}
    for n in range(25,43):
        words=sorted(language(2*n-1))
        checksum=hashlib.sha256()
        for w in words:
            v=list(map(int,w)); det=determinant([v[i:i+n] for i in range(n)])
            assert det != 0
            checksum.update(f"{w} {det}\n".encode())
        out["extension"].append({"order":n,"distinct_factors":len(words),"word_det_sha256":checksum.hexdigest()})
    out["extra_distinct_exact_determinants"]=sum(x["distinct_factors"] for x in out["extension"])
    (ROOT/"verification.json").write_text(json.dumps(out,indent=2)+"\n")
    print(good)
    print("additional nonzero exact determinants",out["extra_distinct_exact_determinants"])
