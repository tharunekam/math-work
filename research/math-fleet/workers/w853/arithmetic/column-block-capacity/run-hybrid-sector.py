"""Generate and independently replay certificates for a first-distance sector."""
import argparse
import fcntl
import gzip
import hashlib
import json
import os
import subprocess
import tempfile
import zlib
from math import factorial
from pathlib import Path

CLI = Path(__file__).resolve().parent / "hybrid-shard.js"
NODE = ["node", "--max-old-space-size=96", str(CLI)]


def read_verified(packet, receipt, order, prefix):
    """Reusing an existing receipt requires the original packet bytes and full mass."""
    try:
        row = json.loads(receipt.read_bytes())
        raw = gzip.decompress(packet.read_bytes())
        contents = json.loads(raw)
        encoded_prefix = contents.get("fixedPrefix", [contents["first"]])
        result = row["receipt"]
        if (row["prefix"] == list(prefix) and result["n"] == order
                and contents["n"] == order and encoded_prefix == list(prefix)
                and result["open"] == "0"
                and int(result["identity"]) == int(list(prefix) == list(range(1, len(prefix) + 1)))
                and int(result["strict"]) + int(result["identity"]) == factorial(order - 1 - len(prefix))
                and row["sourceSHA256"] == hashlib.sha256(raw).hexdigest()):
            return row
    except (OSError, EOFError, zlib.error, ValueError, KeyError, TypeError):
        pass
    return None


def write_json(path, value):
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as stream:
        name = Path(stream.name)
        try:
            stream.write((json.dumps(value, indent=2) + "\n").encode())
            stream.flush()
            os.fsync(stream.fileno())
            os.replace(name, path)
        finally:
            name.unlink(missing_ok=True)


def solve(order, first, folder, second=None):
    if not 1 <= first < order or (second is not None and (not 1 <= second < order or second == first)):
        raise ValueError("invalid fixed distance prefix")
    folder.mkdir(parents=True, exist_ok=True)
    with (folder / f".order-{order}-first-{first}.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        solve_locked(order, first, folder, second)


def solve_locked(order, first, folder, second=None):
    rows = []

    def subdivide(prefix):
        for distance in range(order - 1, 0, -1):
            if distance not in prefix:
                visit((*prefix, distance))

    def visit(prefix):
        name = "prefix-" + "-".join(map(str, prefix))
        packet = folder / (name + ".json.gz")
        receipt = folder / (name + ".receipt.json")
        row = read_verified(packet, receipt, order, prefix)
        if row is not None:
            rows.append(row)
            return

        # An earlier budget split can have durable children without its parent.
        if any(folder.glob(name + "-*.receipt.json")):
            subdivide(prefix)
            return

        with tempfile.TemporaryDirectory(dir=folder) as temporary:
            draft = Path(temporary) / "packet.gz"
            child = subprocess.run([*NODE, "generate", str(draft), str(order), *map(str, prefix)],
                                   capture_output=True, text=True)
            if child.returncode == 0:
                child = subprocess.run([*NODE, "replay", str(draft)],
                                       capture_output=True, text=True)
            if child.returncode:
                resource_failure = (child.returncode in (-9, 137)
                                    or "search budget left a prefix of depth" in child.stderr
                                    or "heap out of memory" in child.stderr.lower())
                if not resource_failure or len(prefix) == order - 1:
                    raise RuntimeError(f"{prefix}: {child.returncode} {child.stderr[-900:]}")
            else:
                row = json.loads(child.stdout)
                draft_receipt = Path(temporary) / "receipt.json"
                write_json(draft_receipt, row)
                if read_verified(draft, draft_receipt, order, prefix) is None:
                    raise ValueError(f"replay did not bind the complete packet for {prefix}")
                os.replace(draft, packet)
                os.replace(draft_receipt, receipt)
                rows.append(row)
                print("verified", order, prefix, row["receipt"]["strict"], flush=True)
                return

        subdivide(prefix)

    fixed = (first,) if second is None else (first, second)
    if second is not None:
        visit(fixed)
    elif first <= 3:
        for distance in range(order - 1, 0, -1):
            if distance != first:
                visit((first, distance))
    else:
        visit((first,))

    total = sum(int(r["receipt"]["strict"]) + int(r["receipt"]["identity"]) for r in rows)
    identity = sum(int(r["receipt"]["identity"]) for r in rows)
    if total != factorial(order - 1 - len(fixed)) or identity != int(fixed == tuple(range(1, len(fixed) + 1))):
        raise ValueError(f"incomplete sector for first distance {first}")
    stem = f"first-{first}" if second is None else f"first-{first}-second-{second}"
    write_json(folder / f"{stem}-index.json",
               {"n": order, "first": first, "covered": str(total), "identity": str(identity),
                "strict": str(total - identity), "prefixes": [r["prefix"] for r in rows],
                **({"second": second} if second is not None else {}),
                "originalRootVerdict": None})


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("order", type=int)
    parser.add_argument("folder", type=Path)
    parser.add_argument("first", type=int, nargs="+")
    parser.add_argument("--second", type=int, help="restrict each first-distance sector to this second distance")
    args = parser.parse_args()
    for first_distance in args.first:
        solve(args.order, first_distance, args.folder, args.second)
