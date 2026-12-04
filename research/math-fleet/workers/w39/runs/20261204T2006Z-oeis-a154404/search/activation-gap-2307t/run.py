"""Run the frozen C++ binary and independently audit threshold-5 witness records."""
from array import array
from collections import Counter, defaultdict
import base64
import gzip
import csv
import hashlib
import json
import math
import os
from pathlib import Path
import random
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
RUN = HERE.parent.parent
OUT = Path(sys.argv[1]).resolve()
OUT.mkdir(parents=True, exist_ok=True)
SOURCE = RUN / "search/milestone-ap-union/bulk_witness.cpp"
SOURCE_ID = "b8225b555bc8853041ab137a32f34fb777e925dc"
CLAMP, CHUNK, ROWS = 5, 2000000, 128
ROW = struct.Struct("<B5H")
SMALL = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read(path):
    return json.loads(Path(path).read_bytes())


def dump(path, value):
    Path(path).write_text(json.dumps(value, indent=2) + "\n")


def blob(path):
    data = Path(path).read_bytes()
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def emit_evidence(label, paths):
    contents = {str(p.relative_to(OUT)):p.read_text() for p in sorted(paths)}
    raw = json.dumps(contents, separators=(",", ":")).encode()
    packed = gzip.compress(raw, mtime=0)
    payload = base64.b64encode(packed).decode()
    pieces = [payload[i:i+3000] for i in range(0,len(payload),3000)]
    print("GAP_EVIDENCE="+json.dumps(dict(label=label,files=list(contents),chunks=len(pieces),
          raw_sha256=hashlib.sha256(raw).hexdigest(),gzip_sha256=hashlib.sha256(packed).hexdigest())),flush=True)
    for i,part in enumerate(pieces):
        print(f"GAP_DATA[{label}][{i}/{len(pieces)}]={part}",flush=True)


def deconflict(plan):
    lo, hi = plan["searchBounds"]
    search = RUN / "search"
    ab = read(search / "milestone-ap-union/complete-union-audit.json")["finite_interval"]
    mitm = read(search / "mitm-531711/selection-receipt.json")["selection"]["config"]
    tr = read(search / "translated-near-misses/receipt.json")["families"]
    ranges = [("91_progressions", *ab), ("MITM", mitm["lower"], mitm["upper"])]
    for i, f in enumerate(tr):
        z = f["wholeCongruence"]
        ranges.append((f"translated_{i}", z["first"], z["first"]+(z["total"]-1)*z["m"]))
    for i, g in enumerate(read(search / "record-prime-gaps/receipt.json")["reports"]):
        ranges.append((f"record_gap_{i}", int(g["p0"])+1, int(g["p1"])-1))
    z = read(RUN / "theory/interval-checkpoint/interval-union-receipt.json")
    ranges += [("62_bit", z["lower_inclusive"], z["upper_exclusive"]-1),
               ("66_bit", 2**65, 2**66-1), ("129_bit", 2**128, 2**129-1)]
    require(all(hi < a or b < lo for _, a, b in ranges), "earlier finite range intersects")
    with (search / "structured-fibonacci/structured-fibonacci-counts.csv").open() as handle:
        structured = [int(r["N"]) for r in csv.DictReader(handle)]
    require(all(n < lo or hi < n for n in structured), "structured target overlaps")
    certs = read(RUN / "row-candidates/certified/receipts.json")["records"]
    reps = [int(x["target_decimal"]) for x in certs]
    require(all(n < lo or hi < n for n in reps), "least CRT representative overlaps")
    return dict(ranges=ranges, structured_fibonacci_targets=len(structured),
                nearest_structured_below=max(n for n in structured if n < lo),
                nearest_structured_above=min(n for n in structured if n > hi),
                certified_crt_targets=len(reps))


def terms(hi):
    f, c = [], []
    a, b, s = 1, 2, 2
    while a <= hi:
        f.append((s, a))
        a, b, s = b, a+b, s+1
    for t in range(1, 1000):
        v = math.comb(2*t, t)//(t+1)
        if v > hi:
            break
        c.append((t, v))
    pairs = defaultdict(list)
    for s, a in f:
        for t, b in c:
            if a+b <= hi:
                pairs[a+b].append((s, t))
    return pairs


def prime(n):
    # First 12 strong-prime bases, below the Sorenson-Webster bound.
    require(0 <= n < 318665857834031151167461, "primality bound")
    if n < 2:
        return False
    for p in SMALL:
        if n % p == 0:
            return n == p
    s, d = 0, n-1
    while d % 2 == 0:
        s, d = s+1, d//2
    for p in SMALL:
        x = pow(p, d, n)
        if x == 1 or x == n-1:
            continue
        for _ in range(s-1):
            x = x*x % n
            if x == n-1:
                break
        else:
            return False
    return True


def prime_table(bound):
    sieve = bytearray(b"\1")*(bound+1)
    sieve[:2] = b"\0\0"
    for p in range(2, math.isqrt(bound)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes((bound-p*p)//p+1)
    return array("I", (i for i, x in enumerate(sieve) if x))


def low_case(n, claimed, pairs, xs, primes):
    rows, triples = [], []
    for x in xs:
        p = n-x
        divisor = None
        for q in primes:
            if q*q > p:
                break
            if p % q == 0:
                divisor = q
                break
        if divisor is None:
            require(p > 2 and prime(p), "exact trial and strong tests disagree")
            triples.extend((s, t, p) for s, t in pairs[x])
        else:
            require(1 < divisor < p and p % divisor == 0, "invalid divisor")
        rows.append([x, p, divisor])
    c = sum(row[2] is None for row in rows)
    require(c == claimed, "low exact claim failed independent trial")
    return dict(n=n, exact_distinct_prime_shifts=c, registered_triples=triples,
                count_registered_triples=len(triples), row_schema=["shift","residual","proper_divisor_or_null_for_prime"],
                all_eligible_shifts=rows)


def sample_record(n, raw, xs, pairs):
    count, *indices = ROW.unpack(raw)
    valid = indices[:count]
    require(count <= CLAMP and len(set(valid)) == count and
            all(i < len(xs) for i in valid) and
            all(i == 65535 for i in indices[count:]), "bad sampled index record")
    actual = [i for i, x in enumerate(xs) if prime(n-x)]
    require(min(len(actual),CLAMP) == count and set(valid).issubset(actual),
            "witness record disagrees with independent full count")
    return dict(n=n, record_hex=raw.hex(), witness_indices=valid,
                exact_distinct_prime_shifts=len(actual),
                exact_registered_triples=sum(len(pairs[xs[i]]) for i in actual))


def main():
    require(blob(SOURCE) == SOURCE_ID, "frozen exact solver mismatch")
    plan = read(HERE / "selection.json")
    replay = subprocess.check_output(["node", str(HERE/"selection.mjs")])
    require(replay == (HERE/"selection.json").read_bytes(), "selection replay mismatch")
    dump(OUT/"deconfliction.json", deconflict(plan))
    lo, hi = plan["searchBounds"]
    pairs = terms(hi-3)
    xs = sorted(pairs)
    require(len(xs) == plan["distinctEligibleShifts"] and xs[-1] <= lo-3, "nonconstant eligibility")
    phases, M = plan["phases"], plan["modulus"]
    require(len({p["residue"]%M for p in phases}) == len(phases), "overlapping residues")
    require(math.isqrt(hi) <= 100000000, "beyond frozen solver sqrt cap")
    binary = OUT / "bulk_witness"
    subprocess.run(["g++","-O3","-std=c++20","-march=native",str(SOURCE),"-o",str(binary),"-lcrypto"],check=True)
    total_hist = [0]*(CLAMP+1)
    all_low, reports, prime_list = [], [], None
    for i,p in enumerate(phases):
        directory = OUT/f"phase-{i+1}"
        directory.mkdir()
        r, N = p["residue"], p["members"]
        first = lo + (r-lo)%M
        require((first, first+(N-1)*M) == (p["first"],p["last"]) and 0 <= hi-p["last"] < M, "phase endpoints")
        require(sum(math.gcd(r-x,M)==1 for x in xs) == p["survivors"], "projection mismatch")
        binary_data = directory / "witnesses.bin"
        cmd = [str(binary),str(lo),str(hi),str(r),str(M),str(CHUNK),str(ROWS),str(CLAMP),str(binary_data)]
        with (directory/"raw.jsonl").open("w") as stdout, (directory/"stderr.log").open("w") as stderr:
            subprocess.run(cmd,stdout=stdout,stderr=stderr,check=True)
        rows = [json.loads(v) for v in (directory/"raw.jsonl").read_text().splitlines()]
        sums = [v for v in rows if "whole_progression_checked" in v]
        require(len(sums)==1 and len(rows)==sum("candidate" in z or "chunk" in z or "whole_progression_checked" in z for z in rows),"unexpected raw record")
        summary = sums[0]
        chunks = [v for v in rows if "chunk" in v]
        low = [v for v in rows if "candidate" in v]
        require(summary["whole_progression_checked"]==N and summary["clamp"]==CLAMP and
                summary["witness_record_bytes"]==ROW.size and summary["first_n"]==first and
                summary["last_n"]==p["last"] and summary["lo"]==lo and summary["hi"]==hi and
                summary["residue"]==r and summary["modulus"]==M,"solver header mismatch")
        sha, total_seen = hashlib.sha256(), 0
        hist = [0]*(CLAMP+1)
        checks = []
        rng = random.Random(2307211761580028+i)
        with binary_data.open("rb") as fp:
            for j,z in enumerate(chunks):
                count = z["records"]
                block = fp.read(count*ROW.size)
                require(len(block)==z["witness_bytes"]==count*ROW.size and
                        hashlib.sha256(block).hexdigest()==z["witness_sha256"], "chunk digest")
                sha.update(block)
                require(z["chunk"]==j+1 and z["first_n"]==first+total_seen*M and
                        z["last_n"]==first+(total_seen+count-1)*M, "chunk endpoints")
                counts = block[::ROW.size]
                h = [counts.count(v) for v in range(CLAMP+1)]
                require(sum(h)==count and h==z["histogram"],"raw witness-byte histogram")
                hist = [a+b for a,b in zip(hist,h)]
                for k in sorted({0, count-1, *(rng.randrange(count) for _ in range(12))}):
                    checks.append(sample_record(first+(total_seen+k)*M,block[k*ROW.size:(k+1)*ROW.size],xs,pairs))
                total_seen += count
            require(not fp.read(1),"extra witness bytes")
        require(total_seen==N and hist==summary["histogram_clamped"] and sha.hexdigest()==summary["witness_stream_sha256"],"whole-stream audit")
        lc=Counter(x["exact_distinct_prime_shifts"] for x in low)
        require(all(lc[v]==hist[v] for v in range(CLAMP)) and len(low)==sum(hist[:-1]) and
                len({z["candidate"] for z in low})==len(low),"low case inventory")
        for z in low:
            n,claimed=z["candidate"],z["exact_distinct_prime_shifts"]
            require(first<=n<=p["last"] and n%M==r,"outside low candidate")
            if prime_list is None:
                prime_list=prime_table(math.isqrt(hi))
            cert=low_case(n,claimed,pairs,xs,prime_list)
            dump(directory/f"exact-{n}.json",cert)
            print("LOW_CASE="+json.dumps({k:v for k,v in cert.items() if k!="all_eligible_shifts"}),flush=True)
            all_low.append([n,claimed,cert["count_registered_triples"]])
        dump(directory/"independent-samples.json",checks)
        total_hist=[a+b for a,b in zip(total_hist,hist)]
        report=dict(phase=i+1,residue=r,first=first,last=p["last"],members=N,
                    histogram_clamped=hist,stream_sha256=sha.hexdigest(),sample_count=len(checks),
                    sample_minimum_exact=min(s["exact_distinct_prime_shifts"] for s in checks),
                    sample_maximum_exact=max(s["exact_distinct_prime_shifts"] for s in checks))
        emit_evidence(f"phase-{i+1}", [path for path in directory.iterdir() if path.name != "witnesses.bin"])
        reports.append(report)
        print("PHASE_RECEIPT="+json.dumps(report),flush=True)
    require(sum(total_hist)==plan["total"], "total mismatch")
    result=dict(execution_commit=os.environ.get("GITHUB_SHA"),frozen_source=SOURCE_ID,
                interval=[lo,hi],tested=sum(total_hist),cutoff=CLAMP,clamped_histogram=total_hist,
                exact_below_cutoff=all_low,terminal_bin_meaning="at least 5 distinct odd prime shifts",
                phases=reports,global_statement_established=False)
    dump(OUT/"receipt.json",result)
    emit_evidence("summary", [OUT/"receipt.json",OUT/"deconfliction.json"])
    binary.unlink()
    print("FINAL_RECEIPT="+json.dumps(result),flush=True)


if __name__ == "__main__":
    main()
