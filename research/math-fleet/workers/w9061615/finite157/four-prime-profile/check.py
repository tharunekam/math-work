"""Verify three complete four-prime phases of the 476-site cover at cutoff 157."""
import argparse
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import sys
import zlib

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify import PRIMES, WIDTH, verify

A = "d46a74f3f8eabfbb030a112b1e1c5b6cd40318476089f976bcc06551e1d4ecfe"
B = "75d309f1839895da2f1a8d0471be9cd9e19c7b1a7b64a0fd2a23934b43ed41b0"
P = "e15fef28f5219b94a8f05292b3a57c9ab4acf3485ea6fda947fd26a465bad616"
LABEL = "1-3-0"


def pinned(path, digest):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"source differs at {path.name}")
    return json.loads(data)


def residues(label):
    return [0, *map(int, label.split("-"))]


def survives(n, label):
    return all(n % p != r for p, r in zip(PRIMES, residues(label)))


def transport(row):
    a, b = row["sign"], row["shift"]
    if a not in (1, -1):
        raise ValueError("invalid affine multiplier")
    sites = 0
    for n in range(1, WIDTH + 1):
        if not survives(n, row["source"]):
            continue
        m = a*n + b
        if not 1 <= m <= WIDTH or not survives(m, row["target"]):
            raise ValueError("invalid transport of an uncovered site")
        if any((a * (m % p - b)) % p != n % p for p in PRIMES):
            raise ValueError("a chosen residue cannot be pulled back")
        sites += 1
    if row["checks"] != sites * len(PRIMES):
        raise ValueError("source plan count differs")
    return sites


def check(old, current, phase=LABEL, new_root=None):
    if new_root is None:
        new_root = LABEL + "-5"
    four = pinned(old / "plan-seven.json", A)
    five = pinned(old / "plan-eleven.json", B)
    stock = pinned(old / "progress.json", P)["weighted_certificates"]
    if phase not in four["representatives"]:
        raise ValueError("the requested four-prime phase has no pinned representative")
    sources = set(five["representatives"])
    moves = {row["target"]: row for row in five["transports"]}
    checked, arms = {}, []
    sites = 0
    with TemporaryDirectory() as temp:
        for r in range(11):
            label = f"{phase}-{r}"
            row = moves.get(label)
            source = label if row is None else row["source"]
            if source not in sources:
                raise ValueError("uncertified plan representative")
            if row is not None:
                sites += transport(row)
            if source not in checked:
                path = current / "certificates" / (source + ".json.zlib")
                if not path.exists():
                    entry = stock[source]
                    data = (old / "certificates" / (source + ".json")).read_bytes()
                    if hashlib.sha256(data).hexdigest() != entry["sha256"]:
                        raise ValueError("predecessor certificate does not match its receipt")
                    path = Path(temp) / (source + ".json.zlib")
                    path.write_bytes(zlib.compress(data))
                checked[source] = verify(path)
            arms.append({"residue": r, "source": source, "transport": row})
    new_images = [row for row in five["transports"] if new_root and row["source"] == new_root]
    image_checks = sum(transport(row) for row in new_images) * len(PRIMES)
    phases = [phase]
    for row in four["transports"]:
        if row["source"] == phase:
            sites += transport(row)
            phases.append(row["target"])
    return {"cutoff": PRIMES[-1], "width": WIDTH, "fixed_primes": PRIMES[:4],
            "phases": sorted(phases), "normalized_five_prime_profiles": 11 * len(phases),
            "new_profile_images": sorted(row["target"] for row in new_images),
            "new_profile_image_inverse_checks": image_checks,
            "representative_certificate_count": len(checked),
            "weighted_leaves": sum(row["leaves"] for row in checked.values()),
            "least_margin": min(row["least_margin"] for row in checked.values()),
            "transported_sites": sites, "inverse_residue_checks": sites * len(PRIMES),
            "arms": arms, "certificates": checked}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("predecessor", type=Path)
    parser.add_argument("--phase", default=LABEL)
    parser.add_argument("--new-root", default=None)
    args = parser.parse_args()
    print(json.dumps(check(args.predecessor, Path(__file__).resolve().parents[1], args.phase, args.new_root), indent=2, sort_keys=True))
