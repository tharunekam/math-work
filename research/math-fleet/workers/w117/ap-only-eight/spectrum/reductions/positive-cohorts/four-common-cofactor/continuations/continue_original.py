"""Retain each existing original ordinal prefix and check its additional signed search."""
import gzip
import hashlib
import json
import os
import shutil
import subprocess
import sys
from pathlib import Path


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def formula(path):
    rows = [[-a, -(a+d), -(a+2*d)] for d in range(1, 139) for a in range(1, 279-2*d)]
    rows += [[a+k*d for k in range(17)] for d in range(1, 18) for a in range(1, 279-16*d)]
    rows += [[-(279-2*d), -(279-d)] for d in range(1, 140)]
    rows += [[-278], [-277], list(range(262, 277))]
    path.write_text("p cnf 278 21602\n" + "".join(" ".join(map(str, r)) + " 0\n" for r in rows))


def git(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def main():
    here = Path(__file__).resolve().parent
    kernel, output, lane = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), int(sys.argv[3])
    output.mkdir(exist_ok=True, parents=True)
    work = output.parent
    plan = json.loads((here / "execution.json").read_text())
    source = work / "original.cnf"
    formula(source)
    assert digest(source) == plan["original_sha256"]
    subprocess.run(["cc", "-O3", "-mpopcnt", "-std=c11", str(kernel / "resume.c"), "-o", str(work / "resume")], check=True)
    subprocess.run(["c++", "-O3", "-std=c++17", str(kernel / "audit.cpp"), "-o", str(work / "audit")], check=True)
    for key in plan["groups"][lane]:
        (rec,) = [v for v in plan["cofactors"] if v["key"] == key]
        actual = Path(rec["source"]).read_bytes()
        assert git(actual) == rec["source_git"]
        previous = json.loads(actual)
        assert rec["guard"] == previous["original_guard"] and previous["complete"] is False
        assert previous["remaining_signed_suffixes"] == rec["expected_frontier"]
        assert rec["parts"] == previous["parts"]
        g = list(map(str, rec["guard"]))
        prefix = work / (key + ".prior.u16")
        with prefix.open("wb") as f:
            for x in rec["parts"]:
                data = Path(x["path"]).read_bytes()
                assert len(data) == x["size"] and git(data) == x["git"]
                assert hashlib.sha256(data).hexdigest() == x["sha256"] and f.tell() == x["offset"]
                f.write(data)
        assert prefix.stat().st_size == 2 * rec["nodes"] and digest(prefix) == rec["raw_sha256"]
        def audit(path):
            a = json.loads(subprocess.check_output([str(work / "audit"), str(source), str(path), *g]))
            assert 2 * a["nodes"] == path.stat().st_size
            return a
        baseline = audit(prefix)
        assert baseline["open"] == rec["expected_frontier"] and baseline["nodes"] == rec["nodes"]
        log = []
        for n, added in enumerate([3500000, 6500000, 18000000, 45000000]):
            out = work / (key + "." + str(n) + ".u16")
            result = subprocess.run([str(work / "resume"), str(source), str(prefix), str(out), str(added), *g], text=True, capture_output=True)
            assert result.returncode in [0, 20], (key, result.returncode, result.stderr, result.stdout)
            with prefix.open("rb") as a, out.open("rb") as b:
                for block in iter(lambda: a.read(1 << 20), b""):
                    assert block == b.read(len(block))
            log.append({"previous_words": prefix.stat().st_size // 2, "extra_budget": added, "exit": result.returncode,
                        "stdout": result.stdout, "output_words": out.stat().st_size // 2, "sha256": digest(out)})
            prefix.unlink()
            prefix = out
            if result.returncode == 20:
                break
        verified = audit(prefix)
        done = not verified["open"]
        assert done == (result.returncode == 20)
        final = output / (key + ".u16.gz")
        with prefix.open("rb") as a, final.open("wb") as b, gzip.GzipFile(fileobj=b, filename="", mode="wb", mtime=0, compresslevel=3) as z:
            shutil.copyfileobj(a, z)
        receipt = {"key": key, "scope": rec["scope"], "historical_id": rec["id"], "guard": rec["guard"],
                   "pipeline_run": os.environ["GITHUB_RUN_ID"], "source_commit": os.environ["GITHUB_SHA"],
                   "input_original_sha256": digest(source), "verified_prior_blob": rec["source_git"],
                   "prior_words": rec["nodes"], "prior_raw_sha256": rec["raw_sha256"], "stages": log,
                   "whole_signed_cofactor": done, "verified": verified, "whole_H4": False, "raw_sha256": digest(prefix),
                   "gzip_sha256": digest(final), "gzip_bytes": final.stat().st_size}
        path = output / (key + ".json")
        path.write_text(json.dumps(receipt, indent=2) + "\n")
        print("W117_COMMON_FOUR", json.dumps({"key": key, "complete": done, "nodes": verified["nodes"],
              "open": len(verified["open"]), "raw_sha256": receipt["raw_sha256"], "gzip_sha256": receipt["gzip_sha256"],
              "receipt_sha256": digest(path)}), flush=True)
        prefix.unlink()


if __name__ == "__main__":
    main()
