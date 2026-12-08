"""Reproducible independent GMP-ECM experiment on the two fixed E1052 layers."""
import argparse
import hashlib
import json
import math
import pathlib
import re
import subprocess
import time
import urllib.request


def valid_cut(n, d):
    if not 1 < d < n or n % d:
        raise ValueError("reported factor does not divide source")
    m = n // d
    bases = (2, 3, 5, 7, 11, 13, 17, 19, 23)
    suspect = {}
    for label, v in (("factor", d), ("cofactor", m)):
        for a in bases:
            residue = pow(a, v - 1, v)
            if math.gcd(a, v) == 1 and residue != 1:
                suspect[label] = {"base": a, "residue": str(residue)}
                break
    return {"divisor": str(d), "cofactor": str(m), "gcd": str(math.gcd(d, m)),
            "fermatCompositeness": suspect}


def public_lookup(b, n, out):
    url = "https://factordb.com/api?query=" + str(n)
    try:
        with urllib.request.urlopen(urllib.request.Request(url, headers={"User-Agent": "E1052 arithmetic research"}), timeout=8) as res:
            raw = res.read(1000000)
        (out / f"factordb-{b}.json").write_bytes(raw)
        body = json.loads(raw)
        hits = [valid_cut(n, int(f)) for f, _ in body.get("factors", []) if 1 < int(f) < n]
        return {"status": body.get("status"), "rawSha256": hashlib.sha256(raw).hexdigest(), "verified": hits}
    except Exception as exc:
        return {"unavailable": str(exc)}


def one_curve(ecm, n, seed, b1, b2):
    cmd = [ecm, "-param", "0", "-sigma", str(seed), str(b1), str(b2)]
    run = subprocess.run(cmd, input=str(n)+"\n", text=True, capture_output=True, timeout=90)
    raw = run.stdout + run.stderr
    if not re.search(r"Using B1="+str(b1)+r"\b", raw):
        raise RuntimeError("curve parameters missing: "+raw)
    if "Step 1 took" not in raw:
        raise RuntimeError("no stage-one timing: "+raw)
    factors = [valid_cut(n, int(m)) for m in re.findall(r"Factor found in step [12]:\s*(\d+)", raw, re.I)
               if 1 < int(m) < n]
    if not factors and (run.returncode != 0 or "Step 2 took" not in raw):
        raise RuntimeError("no verified divisor or completed second stage: "+raw)
    return {"seed": seed, "exit": run.returncode, "factors": factors}, raw


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("directory", type=pathlib.Path)
    parser.add_argument("--ecm", default="ecm")
    parser.add_argument("--count", type=int, default=160)
    parser.add_argument("--b1", type=int, default=50000)
    parser.add_argument("--b2", type=int, default=5000000)
    args = parser.parse_args()
    output = args.directory
    output.mkdir(parents=True, exist_ok=True)
    pre, text = one_curve(args.ecm, 3*2**210+1, 4007218240, 2500, 186156)
    assert any(q["divisor"] == "1358437" for q in pre["factors"]), pre
    (output / "published-control.txt").write_text(text)
    rows = {}
    for b in [13313, 39937]:
        n = (b**64+1)//2
        lookup = public_lookup(b, n, output)
        rows[b] = {"b": b, "N": str(n), "public": lookup, "curves": []}
        print("OMA_EXTERNAL_FACTOR", json.dumps({"b":b, **lookup}), flush=True)
    start = time.monotonic()
    for i in range(args.count):
        for b in [13313, 39937]:
            row = rows[b]
            if row["public"].get("verified") or any(r["factors"] for r in row["curves"]):
                continue
            n = int(row["N"])
            rec, raw = one_curve(args.ecm, n, 20001+i, args.b1, args.b2)
            row["curves"].append(rec)
            with (output / f"ecm-{b}.log").open("a") as f:
                f.write(raw)
            if rec["factors"]:
                print("OMA_VERIFIED_FACTOR", json.dumps({"b":b, **rec}), flush=True)
        if (i+1)%16 == 0:
            print("OMA_ECM_PROGRESS", i+1, flush=True)
        (output / "curves.json").write_text(json.dumps(rows, indent=2)+"\n")
        if all(r["public"].get("verified") or any(c["factors"] for c in r["curves"]) for r in rows.values()):
            break
        if time.monotonic() - start > 540:
            break
    for b, row in rows.items():
        print("OMA_ECM_RESULT", json.dumps({"b": b, "count":len(row["curves"]), "attempted": args.count,
              "B1":args.b1, "B2":args.b2, "public":row["public"],
              "factors":[c for c in row["curves"] if c["factors"]]}), flush=True)


if __name__ == "__main__":
    main()
