"""Compare every source hash and checker result in the native 30-million release."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
from zipfile import ZipFile

def sha(data):
    return hashlib.sha256(data).hexdigest()

def source(repo, pin, path):
    return subprocess.check_output(["git", "-C", str(repo), "show", f"{pin}:{path}"])

def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def rows(doc):
    if isinstance(doc, list):
        return doc
    return doc.get("modules", [doc])

def regroup(repo, pin, base, doc):
    info = doc["interval"]
    start = info["start"]
    parts = [r for r in doc["modules"] if "Part" in r["module"]]
    joined = source(repo, pin, base + f"public/Checked{start}.lean").decode()
    last = int(re.search(r"change \(List\.range (\d+)\)\.all", joined)[1])
    ns = f"A154258.SegmentedPrimeCover.B{start}"
    offsets = [int(m["module"].split("Part")[-1]) for m in parts] + [last]
    out = {}
    for m, first, stop in zip(parts, offsets, offsets[1:]):
        lines = [f"module\n\npublic import Segment{start}Data\npublic import TrialDivisors\n",
                 f"import Init.RCases\n\n@[expose] public section\nnamespace {ns}\n",
                 "set_option maxRecDepth 32768\nset_option maxHeartbeats 0\n"]
        for i in range(first, stop):
            lines.append(f"theorem check{i} : (divisorPage {i}).all (testPrime flags {info['origin']} {info['width']}) = true := by\n  rw [trial_eq{i}]\n  decide +kernel\n")
        lines.append(f"end {ns}\n")
        out[m["module"]] = sha("".join(lines).encode())
    imports = "".join("public import " + r["module"] + "\n" for r in parts)
    rebuilt = re.sub(r"(?:public import Segment[0-9]+Part[0-9]+\n)+", imports, joined, count=1)
    out[f"Checked{start}"] = sha(rebuilt.encode())
    return out

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("archive", type=Path)
    parser.add_argument("--repo", default=".", type=Path)
    args = parser.parse_args()
    base = "research/math-fleet/workers/w47/runs/a154258/bit-prefix/"
    folder = base + "thirty-million/"
    pin = "7103cf2dc1a31d1071183f7f2447df004977e7c3"
    driver = "9e0a9b684c5b6cf8df17aa5679178dd8df9f01e4"
    release_pin = "1ea250033ca6aa9ea7aad65cbc3958a8c2a4e09d"
    manifest = json.loads(source(args.repo, release_pin, folder+"complete-release.json"))
    baseline = json.loads(source(args.repo, driver, base+"four-million-shells/pinned-linux-original-three-after-two-deletions.json"))
    baseline = {r["module"]:r["source_sha256"] for r in baseline["modules"]}
    compared = {}
    symbols = {}
    counts = dict(baseline=0, static=0, linux=0, regrouped=0, axiom_prints=0)
    expected_archive = "5a9e8acb3d2770ebc82da3a20c326d260a52e2487a199222ce77600794cd7a7c"
    assert sha(args.archive.read_bytes()) == expected_archive
    def check(row, expected, version, origin):
        assert row["module"] not in compared
        assert row["source_sha256"] == expected, row["module"]
        assert row["exit_code"] == 0 and "-DwarningAsError=true" in row["command"]
        assert "x86_64-w64-windows-gnu" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
        assert not re.search(r"sorryAx|warning:|error:", row["stdout"])
        for name, text in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", row["stdout"]):
            axioms = set(text.split(", ")) if text else set()
            assert axioms <= {"propext", "Classical.choice", "Quot.sound"}
            assert name not in symbols or symbols[name] == axioms
            symbols[name] = axioms
            counts["axiom_prints"] += 1
        counts[origin] += 1
        compared[row["module"]] = expected
    with ZipFile(args.archive) as archive:
        assert not archive.testzip() and len(archive.namelist()) == 574
        for name in sorted(n for n in archive.namelist() if n.startswith("checks/")):
            row = json.loads(archive.read(name))
            key = row["module"]
            if key in baseline:
                check(row, baseline[key], row["lean"], "baseline")
                continue
            sub = "public" if key=="TranslatedCore" else "sharp-replay" if key.startswith("Sharp") and not key.startswith("SharpOriginal") else "mathlib"
            expected = sha(source(args.repo, pin, folder+sub+"/"+key+".lean"))
            check(row, expected, row["lean"], "static")
        entries = [manifest["common"], *manifest["segments"], manifest["join"],
                   dict(receipt="OriginalThrough30000000Sharp.json", git_blob=manifest["terminal_receipt_blob"])]
        previous = 196443
        for entry in entries:
            name = entry["receipt"]
            linux_raw = source(args.repo, pin, folder+"public-receipts/"+name)
            assert git_blob(linux_raw) == entry["git_blob"]
            linux = json.loads(linux_raw)
            native = json.loads(archive.read("runner/public-receipts/"+name))
            if isinstance(native, dict) and "interval" in native:
                interval = native["interval"]
                assert interval == linux["interval"] and interval["start"] == previous+1
                assert interval["end"] >= interval["start"]
                assert "covers_inputs" in native["modules"][-1]["stdout"]
                previous = interval["end"]
            prior = {r["module"]:r["source_sha256"] for r in rows(linux)}
            derived = {}
            for row in rows(native):
                key = row["module"]
                version = row.get("lean") or native["lean"]
                if prior.get(key) == row["source_sha256"]:
                    check(row, prior[key], version, "linux")
                else:
                    assert "interval" in native and native["page_group_limit"] != linux["page_group_limit"]
                    if not derived:
                        derived = regroup(args.repo, pin, folder, native)
                    check(row, derived[key], version, "regrouped")
        assert previous == 30000000
    assert counts == dict(baseline=250, static=22, linux=2963, regrouped=98, axiom_prints=1155)
    assert len(compared) == 3333 and len(symbols) == 1154
    index = "".join(f"{key} {value}\n" for key,value in sorted(compared.items()))
    print(json.dumps(dict(counts=counts, distinct_modules=len(compared), distinct_declarations=len(symbols),
                          source_sha256_index=sha(index.encode())), sort_keys=True))

if __name__ == "__main__":
    main()
