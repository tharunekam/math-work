"""Find and independently certify a representation at each frozen least CRT residue."""
import base64
import gzip
import hashlib
import json
import math
import os
import re
import subprocess
import sys
import time
from pathlib import Path

ROOT, OUT = (Path(a).resolve() for a in sys.argv[1:])
OUT.mkdir(parents=True, exist_ok=True)
COVERS = ROOT / "theory/joint-row-covers"
GP = ["gp", "-q", "-f", "-s", "128M"]
DEADLINE = time.monotonic() + 48 * 60
PRIMORIAL = math.prod(i for i in range(2, 1001)
                     if all(i % j for j in range(2, math.isqrt(i) + 1)))
FILES = [
    ("pair-odd", "", ("413bd28ba7b4e83df87f2ebef89ebe879775cd3f",),
     ("6fd96b203110b3df36b4880094230419edeef17d",)),
    ("pair-even", "", ("d6cf931384a0cdc159ef186aa0a43b495dfaaea9",),
     ("6c1f628b31ae7500d48298435e99a8597ffb6bd8",)),
    ("three-shifts", "s", ("0db0eb452b8c7d5a68f78f6038e2376aa68a5458",),
     ("8b1fa36ebf097c05b6f40942fe8b34629d28901e",)),
    ("four-shifts", "s", ("3986c7310bdcac7d1f95234204945fde3c454043",
                          "e8f033e5430c8d87de100933cbc01dee6f267035"),
     ("5416b6d46b8dfffd1019e2b410a4495b54a0e30d",
      "fbb58835bdefaefac93d13977b16a86b800bf1a5")),
]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def git_blob(value):
    raw = (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode()
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def load_frozen(folder, stem, expected):
    value = json.loads((COVERS / folder / (stem + ".json")).read_bytes())
    parts = [value] if len(expected) == 1 else [value[:2], value[2:]]
    require(tuple(map(git_blob, parts)) == expected, "frozen blob mismatch: " + folder + "/" + stem)
    return value if isinstance(value, list) else [value]


def receipts():
    for folder, plural, cert_ids, receipt_ids in FILES:
        certs = load_frozen(folder, "certificate" + plural, cert_ids)
        reports = load_frozen(folder, "receipt" + plural, receipt_ids)
        require(len(certs) == len(reports), "different certificate and receipt counts")
        for i, (cert, report) in enumerate(zip(certs, reports)):
            label = f"{folder}-{i+1}"
            yield label, cert, report


def write_status(directory, record, stage):
    record["status"] = stage
    raw = json.dumps(record, separators=(",", ":"))
    (directory / "receipt.json").write_text(json.dumps(record, indent=2) + "\n")
    print("ROW_STAGE=" + raw, flush=True)


def seconds(deadline):
    remaining = min(deadline, DEADLINE) - time.monotonic()
    if remaining <= 0:
        raise TimeoutError("stage deadline reached")
    return remaining


def gp(directory, script, deadline, log_name=None):
    source = "default(parisizemax,2000000000);\n" + script + "\nquit\n"
    proc = subprocess.run(GP, cwd=directory, input=source, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, timeout=seconds(deadline))
    if log_name:
        (directory / log_name).write_text(proc.stdout)
    errors = [line for line in proc.stdout.splitlines() if "***" in line and "Warning:" not in line]
    require(proc.returncode == 0 and not errors,
            f"PARI error {proc.returncode}: {proc.stdout[-500:]}")
    return proc.stdout.splitlines()


def crt(cert, receipt):
    r, m = int(cert["parity"]), 2
    for modulus, residue in cert["residues"]:
        q, a = int(modulus), int(residue)
        require(q > 1 and 0 <= a < q and math.gcd(m, q) == 1, "invalid CRT coordinate")
        r += m * (((a - r) * pow(m, -1, q)) % q)
        m *= q
    require((m, r) == (int(receipt["crtModulus"]), int(receipt["crtResidue"])),
            "independent CRT differs from receipt")
    require(0 < r < m and cert["period"] == receipt["period"] == 10080,
            "representative or period out of bounds")
    require([row["shift"] for row in receipt["rows"]] == cert["shifts"], "mismatched shift lists")
    return m, r


def fibonacci_terms(n):
    s, f, following = 2, 1, 2
    while f < n:
        yield s, f
        s, f, following = s + 1, following, f + following


def fib_pair(s):
    if s == 0:
        return 0, 1
    a, b = fib_pair(s // 2)
    c, d = a * (2 * b - a), a * a + b * b
    return (d, c + d) if s % 2 else (c, d)


def checked_shifts(n, m, terms, shifts):
    counts = {}
    for shift in shifts:
        count = 0
        for _, f in terms:
            p = n - f - shift
            if p > 2 and p % 2:
                require(1 < math.gcd(p, m) < p, "screened row lacks an explicit proper divisor")
                count += 1
        counts[str(shift)] = count
    return counts


def probe_batch(directory, batch, deadline):
    numbers = ",".join(str(row[2]) for row in batch)
    lines = gp(directory, "v=[" + numbers + "];\n"
               'i=1;while(i<=#v && !ispseudoprime(v[i]),i++);print("INDEX=",i);', deadline)
    indexes = [int(m[1]) for line in lines if (m := re.fullmatch(r"INDEX=(\d+)", line))]
    require(len(indexes) == 1 and 1 <= indexes[0] <= len(batch)+1, "invalid PARI probe reply")
    checked = indexes[0]
    return ((None, len(batch)) if checked > len(batch) else (batch[checked-1], checked))


def search(directory, n, m, terms, screened):
    deadline = time.monotonic() + 145
    batch = []
    probes, visits, t, catalan = 0, 0, 1, 1
    while catalan < n:
        seconds(deadline)
        if catalan not in screened:
            for s, f in reversed(terms):
                visits += 1
                if visits % 128 == 0:
                    seconds(deadline)
                p = n - f - catalan
                if p <= 2 or p % 2 == 0:
                    continue
                if 1 < math.gcd(p, PRIMORIAL) < p or 1 < math.gcd(p, m) < p:
                    continue
                batch.append((s, t, p))
                if len(batch) == 32:
                    hit, tested = probe_batch(directory, batch, deadline)
                    probes += tested
                    if hit:
                        return hit, visits, probes
                    batch = []
        catalan = catalan * 2 * (2*t + 1) // (t + 2)
        t += 1
    if batch:
        hit, tested = probe_batch(directory, batch, deadline)
        probes += tested
        if hit:
            return hit, visits, probes
    raise RuntimeError("probe found no probable-prime residual; case left unresolved")


def certify(directory, record, p):
    binding = ('((type(c)=="t_INT" && c==n) || '
               '(type(c)=="t_VEC" && #c>0 && c[1][1]==n))')
    prefix = f"n={p};\n"
    lines = gp(directory, prefix + 'c=primecert(n);\nif(' + binding +
               ',write("certificate.gp",c);print("ECPP_CREATED"));',
               time.monotonic() + 540, "construct.log")
    require("ECPP_CREATED" in lines, "no matching certificate constructed")
    write_status(directory, record, "certificate_constructed")
    lines = gp(directory, prefix + 'c=read("certificate.gp");\nif(' + binding +
               ' && primecertisvalid(c),print("ECPP_VERIFIED"));',
               time.monotonic() + 95, "validate.log")
    require("ECPP_VERIFIED" in lines, "fresh process rejected certificate")
    raw = (directory / "certificate.gp").read_bytes()
    packed = gzip.compress(raw, mtime=0)
    (directory / "certificate.gp.gz").write_bytes(packed)
    payload = base64.b64encode(packed).decode("ascii")
    chunks = [payload[i:i+3000] for i in range(0, len(payload), 3000)]
    record.update(raw_bytes=len(raw), compressed_bytes=len(packed),
                  certificate_sha256=hashlib.sha256(raw).hexdigest(),
                  compressed_sha256=hashlib.sha256(packed).hexdigest(), chunks=len(chunks))
    write_status(directory, record, "odd_prime_representation_certified")
    for i, chunk in enumerate(chunks):
        print(f"ROW_CERT[{record['id']}][{i}/{len(chunks)}]={chunk}", flush=True)


def main():
    cases = list(receipts())
    require(len(cases) == 10, "expected exactly ten frozen cases")
    version = subprocess.check_output(["gp", "--version"], stderr=subprocess.STDOUT, text=True).strip()
    statuses = []
    seen = set()
    for label, cert, receipt in cases:
        directory = OUT / label
        directory.mkdir(exist_ok=False)
        record = dict(id=label, parity=cert["parity"], shifts=cert["shifts"], pari=version,
                      commit=os.getenv("GITHUB_SHA"), screen_basis="proper gcd at this representative")
        try:
            seconds(DEADLINE)
            m, n = crt(cert, receipt)
            require(n not in seen, "duplicated representative")
            seen.add(n)
            record.update(target_decimal=str(n), modulus_decimal=str(m), target_bits=n.bit_length())
            write_status(directory, record, "crt_checked")
            terms = list(fibonacci_terms(n))
            counts = checked_shifts(n, m, terms, cert["shifts"])
            record.update(screened_odd_residuals=counts, last_fibonacci_index=terms[-1][0])
            write_status(directory, record, "fixed_rows_screened_by_proper_divisors")
            (s, t, p), visits, probes = search(directory, n, m, terms, set(cert["shifts"]))
            f, c = fib_pair(s)[0], math.comb(2*t, t) // (t+1)
            require(p + f + c == n and 2 <= s <= n+1 and 1 <= t <= n
                    and p > 2 and p % 2 == 1, "witness identity or index failed")
            record.update(s=s, t=t, prime_decimal=str(p), prime_bits=p.bit_length(),
                          fibonacci_decimal=str(f), catalan_decimal=str(c),
                          visited_pairs=visits, probed_residuals=probes)
            write_status(directory, record, "probable_prime_identity_checked")
            certify(directory, record, p)
        except (ValueError, RuntimeError, TimeoutError, OSError, subprocess.SubprocessError) as error:
            record["last_stage"] = record.get("status", "input")
            record["error"] = str(error)[:1000]
            write_status(directory, record, "unresolved")
        statuses.append((label, record["status"]))
    summary = dict(cases=statuses, certified=sum(s == "odd_prime_representation_certified"
                                                for _, s in statuses))
    (OUT / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print("ROW_SUMMARY=" + json.dumps(summary), flush=True)
    return 0 if summary["certified"] == len(cases) else 1


if __name__ == "__main__":
    sys.exit(main())
