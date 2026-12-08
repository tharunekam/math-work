"""Reconstruct the completed rank-44 omitted-29 shards and their integer certificates."""
import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
WIDTH = 307
BASE = (3, 5, 7, 11, 13, 17, 19)
PERIOD = 4_849_845
def prime(n):
    return n >= 2 and all(n % d for d in range(2, int(n**0.5) + 1))

def check_weights(a, value, fixed=BASE):
    stock = []
    private = {p: [] for p in fixed}
    for x in range(1, WIDTH + 1):
        owners = [p for p in fixed if (a + x) % p == 0]
        if not owners:
            stock.append(x)
        elif len(owners) == 1:
            private[owners[0]].append(x)
    kind = value["kind"]
    if kind == "forced-private":
        return any(len(hits) < 2 for hits in private.values())
    if kind == "unresolved":
        return False
    scale = value.get("scale", 1)
    weights = value.get("weights", [0] * len(stock))
    assert len(weights) == len(stock) and isinstance(scale, int) and scale > 0
    assert all(type(w) is int and 0 <= w <= scale for w in weights)
    delta = sum(weights) - (43 - len(fixed)) * scale
    for p in range(23, WIDTH, 2):
        if not prime(p) or p == 29 or p in fixed:
            continue
        counts = [0]*p
        sums = [0]*p
        for x, w in zip(stock, weights):
            counts[x % p] += 1
            sums[x % p] += w
        for possible in private.values():
            taken = [0]*p
            for x in possible:
                taken[x % p] += 1
            for r in range(p):
                if len(possible) - taken[r] < 2:
                    counts[r] = 0
        allowed = [v for n, v in zip(counts, sums) if n >= 2]
        if p == 23:
            if kind == "compulsory-23-blocked":
                return len(allowed) == 0
            assert allowed
            delta -= max(allowed) - scale
        else:
            delta -= max(0, max(allowed, default=0) - scale)
    assert kind == "weights"
    return delta == value["margin"] and delta > 0

def split_at_31(phase, record, binary, require_full):
    assert record["phase"] == phase
    rows = dict(record["direct"])
    weights = {int(key): value for key, value in record["weighted"].items()}
    assert not set(rows).intersection(weights)
    assert sorted(set(rows) | set(weights)) == list(range(-1, 31))
    for residue, n in rows.items():
        if binary:
            run = subprocess.run([binary, "--split31", str(phase), str(residue), str(record["budget"])],
                                 capture_output=True, text=True, check=True)
            assert list(map(int, run.stdout.split())) == [0, n]
        elif require_full:
            raise AssertionError("use --native for the rank-44 branch checks")
    for residue, data in weights.items():
        lift = data["z"]
        assert residue >= 0 and lift % (23*PERIOD) == phase
        assert (lift + residue) % 31 == 0
        assert check_weights(lift, data["certificate"], (*BASE,23,31))
    return 1 + sum(rows.values()) + len(weights)

def audit_shard(filename, binary, require_full):
    data = json.loads(filename.read_text())
    lo, hi, budget = (data[k] for k in ("lo", "hi", "budget"))
    expected = dict(data["nontrivial"])
    unknown = set(data["unresolved"])
    assert len(unknown) == len(data["unresolved"]) and not unknown.intersection(expected)
    if binary:
        run = subprocess.run([binary, str(lo), str(hi), str(budget)], capture_output=True,
                             check=True, text=True)
        actual, capped = {}, set()
        ends = []
        for line in run.stdout.splitlines():
            tag, *items = line.split()
            if tag == "W":
                raise AssertionError(f"positive candidate at {items}")
            nums = list(map(int, items))
            if tag == "U":
                assert len(nums) == 1 and nums[0] not in capped
                capped.add(nums[0])
            elif tag == "N":
                assert len(nums) == 2 and nums[0] not in actual
                actual[nums[0]] = nums[1]
            elif tag == "T":
                ends.append(nums)
            else:
                raise AssertionError(line)
        assert ends == [[data["representatives"], data["rootRejected"]]]
        assert capped == unknown and actual == expected
    weight_file = HERE / "weights" / filename.name
    waiting = set(unknown)
    if weight_file.is_file():
        part = json.loads(weight_file.read_text())
        assert (part["lo"], part["hi"]) == (lo, hi)
        for row in part["rows"]:
            phase = row["phase"]
            assert phase in waiting and check_weights(phase, row)
            waiting.remove(phase)
        assert waiting == set(part["pending"])
    for phase in list(waiting):
        exact = HERE / "fractional" / f"{phase}.json"
        if exact.is_file():
            proof = json.loads(exact.read_text())
            assert proof["phase"] == phase
            if check_weights(phase, proof["certificate"]):
                waiting.remove(phase)
    lift_states = {}
    for phase in list(waiting):
        lf = HERE / "lifts" / f"{phase}.json"
        if not lf.is_file():
            continue
        cert = json.loads(lf.read_text())
        assert cert["phase"] == phase
        branches = dict(cert["branches"])
        assert len(branches) == len(cert["branches"])
        undecided = set(cert["unfinished"])
        assert len(undecided)==len(cert["unfinished"]) and not undecided.intersection(branches)
        assert sorted(set(branches) | undecided) == [phase + t*PERIOD for t in range(23)]
        # The root splits into exactly 23 different residues of the mandatory prime.
        for a, nodes in branches.items():
            if binary:
                run = subprocess.run([binary, "--lift", str(a), str(cert["budget"])],
                                     check=True, capture_output=True, text=True)
                assert list(map(int, run.stdout.split())) == [0, nodes]
            else:
                assert not require_full, "use --native for the complete lift audit"
        open_lifts = set(undecided)
        extra_cost = {}
        for a in undecided:
            weight_file = HERE / "lift-weights" / f"{a}.json"
            if weight_file.is_file():
                row = json.loads(weight_file.read_text())
                assert row["phase"] == a
                if check_weights(a, row["certificate"], (*BASE,23)):
                    open_lifts.remove(a)
        for a in list(open_lifts):
            proof_file = HERE / "split31" / f"{a}.json"
            if proof_file.is_file():
                extra_cost[a] = split_at_31(a, json.loads(proof_file.read_text()), binary, require_full)
                open_lifts.remove(a)
        if open_lifts:
            continue
        waiting.remove(phase)
        lift_states[phase] = 1 + sum(branches.values()) + len(undecided) + sum(v-1 for v in extra_cost.values())
    if require_full:
        assert not waiting, f"unresolved {sorted(waiting)}"
    assert data["representatives"] == data["rootRejected"] + data["completeDirectPhases"] + len(unknown)
    assert data["certifiedRepresentativeStates"] == (data["representatives"] - len(unknown)
                                                      + sum(v - 1 for v in expected.values()))
    return {"lo": lo, "hi": hi, "representatives": data["representatives"],
            "uncapped": data["completeDirectPhases"], "weighted": len(unknown) - len(waiting),
            "not_yet_resolved": len(waiting), "rejected_at_root": data["rootRejected"],
            "states": data["certifiedRepresentativeStates"] + len(unknown) - len(waiting)
                      + sum(n - 1 for n in lift_states.values()),
            "nodes": {**expected, **lift_states}}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--native", action="store_true")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    parts = sorted((HERE/"parts").glob("*.json"))
    with tempfile.TemporaryDirectory() as tmp:
        binary = str(Path(tmp)/"reverse") if args.native else None
        if binary:
            subprocess.run([os.environ.get("CXX", "g++"), "-std=c++17", "-O3", "-Wall",
                            "-Wextra", "-Werror", str(HERE/"reverse.cpp"), "-o", binary], check=True)
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            rows = list(pool.map(lambda p: audit_shard(p, binary, args.full), parts))
    ranges = [(v["lo"], v["hi"]) for v in rows]
    assert all(a[1] <= b[0] for a, b in zip(ranges, ranges[1:]))
    if args.full:
        front = (PERIOD - WIDTH - 1)//2 + 1
        expected = [(lo, min(front, lo+32768)) for lo in range(0, front, 32768)]
        expected.append((PERIOD - WIDTH, PERIOD - WIDTH//2))
        assert ranges == expected
    nstates = sum(v["states"] for v in rows)
    count = sum(v["representatives"] for v in rows)
    nontrivial = sorted((a, n) for v in rows for a, n in v["nodes"].items())
    h = hashlib.sha256()
    for a, n in nontrivial:
        h.update(f"{a} {n}\n".encode("ascii"))
    result = {"shards": len(parts), "phases": count, "states": nstates,
              "root": sum(v["rejected_at_root"] for v in rows),
              "complete_direct": sum(v["uncapped"] for v in rows),
              "weighted": sum(v["weighted"] for v in rows),
              "pending": sum(v["not_yet_resolved"] for v in rows),
              "nontrivial_phase_counts_sha256": h.hexdigest()}
    if args.full:
        assert count == (PERIOD + 1)//2 and not result["pending"]
        fixed = (PERIOD - WIDTH - 1) * ((PERIOD + 1)//2) % PERIOD
        result["unreflected_states"] = 2*nstates - dict(nontrivial).get(fixed,1)
    print(json.dumps(result, sort_keys=True))
    if args.out:
        args.out.write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")

if __name__ == "__main__":
    main()
