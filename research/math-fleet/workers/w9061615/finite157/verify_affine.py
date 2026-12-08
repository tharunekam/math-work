"""Replay affine maps from certified source profiles to 43 further normalized profiles."""
from pathlib import Path
import json
from verify import PRIMES, WIDTH, verify

BASE = Path(__file__).parent
FIXED = PRIMES[:5]


def residues(label):
    values = [0, *map(int, label.split("-"))]
    if len(values) != len(FIXED) or any(not 0 <= r < p for p, r in zip(FIXED, values)):
        raise ValueError("invalid normalized profile")
    return values


def survives(n, profile):
    return all(n % p != r for p, r in zip(FIXED, profile))


def check():
    plan = json.loads((BASE / "affine157.json").read_text())
    if (plan["cutoff"], plan["width"]) != (PRIMES[-1], WIDTH):
        raise ValueError("unexpected finite interval")
    sources = set(plan["new_representatives"])
    checked = set()
    for label in sources:
        verify(BASE / "certificates" / (label + ".json.zlib"))
    sites_checked = 0
    residue_checks = 0
    for row in plan["new_transports"]:
        source, target = row["source"], row["target"]
        sign, shift = row["sign"], row["shift"]
        if source not in sources or target in sources or target in checked or sign not in (-1, 1):
            raise ValueError("invalid transport endpoints")
        checked.add(target)
        origin, destination = residues(source), residues(target)
        row_checks = 0
        for n in range(1, WIDTH + 1):
            if not survives(n, origin):
                continue
            image = sign * n + shift
            if not 1 <= image <= WIDTH or not survives(image, destination):
                raise ValueError("a surviving source site has no surviving target image")
            for p in PRIMES:
                if (sign * (image % p - shift)) % p != n % p:
                    raise ValueError("inverse residue map failed")
                row_checks += 1
            sites_checked += 1
        if row_checks != row["checks"]:
            raise ValueError("the independent check count differs from the original affine map")
        residue_checks += row_checks
    return {"source_profiles": len(sources), "additional_profiles": len(checked),
            "new_raw_profiles": len(checked | sources), "surviving_sites_checked": sites_checked,
            "inverse_residue_checks": residue_checks}


if __name__ == "__main__":
    print(json.dumps(check(), sort_keys=True))
