"""Compare W05's independent coordinate polynomials to checkpoint 42 and replay it."""
from importlib.util import module_from_spec, spec_from_file_location
import hashlib
import json
from pathlib import Path

FLEET = Path("research/math-fleet/workers")
W05 = FLEET / "w05/runs/20261203T2355Z-jsp000899"
CP42 = FLEET / "w9061612/cp42"

def load(name, path):
    spec = spec_from_file_location(name, path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def git_hash(data):
    return hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()

def main():
    original = W05 / "resume_20261205/guarded_256_33/audit_256.py"
    assert git_hash(original.read_bytes()) == "c45d375119571d8437c64384377a27fd10604e4f"
    audit = load("original_w05", original)
    check = load("checkpoint42", CP42 / "verify_quadratic.py")
    source = (W05 / "resume_20261206/w05-hosted-47704088500-1/retry-results41.json").read_bytes()
    assert hashlib.sha256(source).hexdigest() == check.PREDECESSOR_SHA256
    row, = [r for r in json.loads(source) if r.get("unresolved")]
    rooted = audit.coordinate_lengths(tuple(row["J"]), row["mask"], row["word"])
    walked = check.path_forms(row)
    assert set(rooted) == set(walked)
    assert all(walked[k] == rooted[k] for k in rooted)
    groups = set(rooted.values())
    powers = tuple(max(abs(h[i]) for form in groups for h, _ in form) for i in range(2))
    assert (len(rooted), len(groups), powers) == (26, 8, (4, 2))
    for form in groups:
        numerator = sum((coefficient * audit.num(h, powers) for h, coefficient in form), audit.Z)
        assert numerator.as_dict() == check.numerator(form, powers).as_dict()
    expected = json.loads((CP42 / "certificate.json").read_text())
    assert len(expected) == 12 and all(case["excluded"] for case in expected)
    assert check.eliminate(row) == expected
    print("26 site pairs, eight normalized coefficient tables and twelve rank certificates agree.")

if __name__ == "__main__":
    main()
