"""Verify all native eleven-row receipts and the signed unit exchanges, with Python 3.10+."""
import hashlib
import itertools
import json
import re
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent
NATIVE = ROOT / "native"
PRODUCER = "ff0f3028f77c4a679dd5aa1188b0adf4e3fa05a1"
UNCAPPED = "4ad0dda7b2a87046f34e52282a36f2e9210ca39e"
HASHES = {
    "middle_forced.cjs": "91220fda8b224c7fed3769f6764cfe289ddb923ebed9d0088ccad4b9396e740b",
    "order11_audit.cpp": "f11025fff7dae0d00f76313a43f7f4ddfa84619721a67b1d4e70fa05d6fa62e7",
    "replay_all.cpp": "749d68e97192c98cf5082672d6702bfd8a75f844c9b3dbe83e402e7a4cc67005",
}


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def signed_column(rows, chamber):
    result = []
    for row in rows:
        if row & chamber != row:
            result.append(0)
            continue
        vertex = chamber ^ row
        result.append((-1) ** (row & (vertex - 1)).bit_count())
    return result


def det(columns):
    # Transposing the matrix leaves its determinant invariant.
    a = [col[:] for col in columns]
    sign = divisor = 1
    for k in range(len(a) - 1):
        i = next((i for i in range(k, len(a)) if a[i][k]), None)
        if i is None:
            return 0
        if i != k:
            a[k], a[i] = a[i], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k + 1, len(a)):
            for j in range(k + 1, len(a)):
                numerator = pivot * a[i][j] - a[i][k] * a[k][j]
                q, r = divmod(numerator, divisor)
                require(r == 0, "inexact Bareiss step")
                a[i][j] = q
        divisor = pivot
    return sign * a[-1][-1]


def verify_witness(rows, chambers):
    require(len(set(rows)) == len(set(chambers)) == len(rows) == len(chambers) == 11,
            "duplicate or missing labels")
    require(all(0 <= r < 512 and r.bit_count() == 4 for r in rows), "ridge labels")
    require(all(0 <= c < 512 and c.bit_count() == 5 for c in chambers), "chamber labels")
    basis = [signed_column(rows, c) for c in chambers]
    value = det(basis)
    require(abs(value) == 5, "witness determinant")
    contained = exchanges = 0
    for vertices in itertools.combinations(range(9), 5):
        c = sum(1 << v for v in vertices)
        col = signed_column(rows, c)
        nums = [det(basis[:i] + [col] + basis[i+1:]) for i in range(11)]
        if all(x % 5 == 0 for x in nums):
            contained += 1
        else:
            require(any(abs(x) == 1 for x in nums), ("unit exchange missing", rows, c))
            exchanges += 1
    return {"rows": rows, "chambers": chambers, "signed_determinant": value,
            "chambers_in_lattice": contained, "chambers_with_unit_exchange": exchanges}


def check_run(record, uncapped):
    k = record["part"]
    require(record["generator_exit"] == record["auditor_exit"] == 0, ("process exit", k))
    auditor = "replay_all.cpp" if uncapped else "order11_audit.cpp"
    require(record["source_sha256"] ==
            {p: HASHES[p] for p in ("middle_forced.cjs", auditor)}, ("source", k))
    err = record["generator_stderr"].splitlines()
    require(f"seed partition {k} 64 5553 {len(range(k,5553,64))}" in err, ("seeds", k))
    require(err[-1] == f"final {k} 64 candidate {record['examined']} accepted including "
            f"interparent repetitions {record['accepted']}", ("generator count", k))
    lines = record["auditor_stdout"].splitlines()
    families = re.fullmatch(r"families (\d+) only_degree_two_candidates (\d+)", lines[-3])
    require(families and int(families[1]) == record["accepted"], ("family count", k))
    hist = record["histogram"]
    require(lines[-2].split() == ["determinant_histogram", *map(str, hist)], ("bins", k))
    require(len(hist) >= 6 and all(isinstance(x, int) and x >= 0 for x in hist), ("bins", k))
    require(not any(hist[6:]), ("larger determinant", k))
    require(lines[-1] == f"exceptions {hist[5]}" and record["exceptions"] == hist[5],
            ("exception count", k))
    events = []
    for line in lines[:-3]:
        words = line.split()
        require(len(words) == 26 and words[:3] == ["exception", "5", "rows"]
                and words[14] == "columns", ("exception format", k))
        events.append((tuple(map(int, words[3:14])), tuple(map(int, words[15:]))))
    require(len(events) == (hist[5] if uncapped else min(hist[5], 4)), ("witness count", k))
    return events


def main():
    for name, digest in HASHES.items():
        require(hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == digest, name)
    primary = {}
    replay = {}
    for start in range(0,64,8):
        path = NATIVE / f"parts-{start:02}-{start+7:02}.json"
        packet = json.loads(path.read_text())
        group = packet["shards"]
        ids = list(range(start, start+8))
        require(packet["source_commit"] == PRODUCER and packet["partitions"] == 64
                and packet["parts"] == ids == [r["part"] for r in group], path)
        sums = [sum(b) for b in zip(*(r["histogram"] for r in group), strict=True)]
        require(sums == packet["determinant_histogram"] and sum(sums) == packet["determinants"]
                and sum(r["exceptions"] for r in group) == packet["exceptions"]
                and sum(r["accepted"] for r in group) == packet["families_including_interparent_repetitions"], path)
        primary.update((r["part"], r) for r in group)
    for path in sorted(NATIVE.glob("all-exceptions-*.json")):
        packet = json.loads(path.read_text())
        require(packet.get("auditor", packet.get("source")) == UNCAPPED, path)
        for r in packet["shards"]:
            require(r["part"] not in replay, ("duplicate replay", path))
            replay[r["part"]] = r
    require(set(replay) == {k for k,r in primary.items() if r["exceptions"] > 4}, "replay coverage")
    counts = Counter()
    for k, record in primary.items():
        events = check_run(record, False)
        if k in replay:
            other = replay[k]
            for field in ("examined", "accepted", "histogram", "exceptions", "generator_stderr"):
                require(record[field] == other[field], ("replay mismatch", k, field))
            full = check_run(other, True)
            require(events == full[:len(events)], ("replay prefix", k))
            events = full
        counts.update(events)
    hist = [sum(b) for b in zip(*(r["histogram"] for r in primary.values()), strict=True)]
    require(sum(counts.values()) == hist[5] and len(counts) == 5, "exception coverage")
    witnesses = []
    for (rows, columns), count in sorted(counts.items()):
        witness = verify_witness(rows, columns)
        witness["occurrences"] = count
        witnesses.append(witness)
    return {"partitions": len(primary), "uncapped_partitions": sorted(replay),
            "candidate_row_presentations": sum(r["examined"] for r in primary.values()),
            "accepted_row_presentations": sum(r["accepted"] for r in primary.values()),
            "actual_determinants": sum(hist), "absolute_histogram": hist,
            "exceptional_witnesses": witnesses, "generator_and_auditor_source": PRODUCER,
            "uncapped_auditor_source": UNCAPPED, "source_sha256": HASHES}


if __name__ == "__main__":
    print(json.dumps(main(), indent=2))
