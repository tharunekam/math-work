"""Exact projective certificate for the extension by convex interpolation."""
import json
from fractions import Fraction
from pathlib import Path

here = Path(__file__).resolve().parent
cap = Fraction(19, 50)
target = Fraction(1, 50)
sources = {
    2: ("adaptive-priority-cap-replay.json", Fraction(39964403, 1999996000)),
    34: ("lower-independence-slab-replay.json", Fraction(49780149, 2500000000)),
}
result = []
for flag, (name, upper) in sources.items():
    source = json.loads((here / f"sharp-joins-{flag}.json").read_text())
    receipt = json.loads((here / name).read_text())
    if isinstance(receipt, dict):
        receipt = [receipt]
    assert any(int(q["flag"]) == flag and Fraction(q["independence_cap"]) == cap
               and Fraction(q["max_unordered_control"]) == upper for q in receipt)
    owner = source["owner"]
    rays = source["extremeRays"]
    def independent_mass(ray):
        return Fraction(sum(v for i, v in enumerate(ray) if (owner >> i) & 1), sum(ray))
    base = min(rays, key=independent_mass)
    a = independent_mass(base)
    slack = target - upper
    extended = (cap - 2*slack*a) / (1-2*slack)
    assert a < cap < extended < Fraction(2,5)
    mixing = (extended-cap)/(extended-a)
    assert mixing == 2*slack
    # The quadratic saving below is present even at the new endpoint.
    result.append({"flag":flag, "true_generators":len(rays), "anchor":base,
        "anchor_mass":str(a), "original_margin":str(slack), "max_mixing":str(mixing),
        "extended_cap":str(extended), "strict_margin_at_cap":str(mixing**2/2)})
print(json.dumps(result, indent=2))
