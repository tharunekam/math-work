"""Compare every original arithmetic proof, object, diagnostic and axiom to its immutable source."""
from pathlib import Path
from zipfile import ZipFile
import hashlib
import json
import re
import subprocess
import sys

SOURCE = "6161e08281d69455ee444af7943d47c07e6f0da5"
RUN = 47560084312
JOB = 145799102947
ARTIFACT = 15961301876
EXPECTED_SHA = "496e2733b4ac736e72fe582466e62b4a4880f4838468d85d7ea38a704cf2314d"
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
ROOT = Path("research/math-fleet/workers/w51/runs/w51-rule30-20261205t0806z/candidate")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def main(archive, original, output):
    assert archive.stat().st_size == 6086925 and sha(archive.read_bytes()) == EXPECTED_SHA
    git = lambda *args: subprocess.check_output(["git", "-C", str(original), *args], text=True).strip()
    assert git("rev-parse", "HEAD") == SOURCE
    mods = ["W51CoverageKernel", "W51CoverageChain", "W51CoverageArithmetic"]
    mods.extend("W51CoverageData" + str(i) for i in range(16))
    mods.extend("W51CoverageBlock" + str(i) for i in range(16))
    members = {"receipt.json", "center-coverage.json"}
    rows = {}
    with ZipFile(archive) as z:
        for n in mods:
            members.update([n + ".source.lean", n + ".stdout", n + ".stderr",
                            "compiled/" + n + ".lean", "compiled/" + n + ".olean"])
        seen = [i.filename for i in z.infolist() if not i.is_dir()]
        assert len(seen) == 177 and set(seen) == members and not z.testzip()
        r = json.loads(z.read("receipt.json"))
        assert r["passed"] is True and r["root_proved"] is False and r["source_commit"] == SOURCE
        assert str(r["run"]) == str(RUN) and set(r["files"]) == set(mods)
        assert "4.33.1" in r["lean"] and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in r["lean"]
        assert r["release_sha256"] == "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
        for n in mods:
            record = r["files"][n]
            part = "seven-history" if n == "W51CoverageKernel" else "center-coverage"
            path = ROOT / part / (n + ".lean")
            source = z.read(n + ".source.lean")
            assert source == (original / path).read_bytes()
            blob = hashlib.sha1(b"blob " + str(len(source)).encode() + b"\0" + source).hexdigest()
            assert blob == git("rev-parse", "HEAD:" + path.as_posix())
            assert sha(source) == record["source_sha256"]
            assert not re.search(rb"\b(?:sorry|admit|sorryAx|axiom|native_decide)\b", source)
            namespace, = re.findall(r"^namespace ([\w.]+)$", source.decode(), re.M)
            exports = [namespace + "." + k for k in re.findall(r"^#print axioms (\w+)$", source.decode(), re.M)]
            assert record["exports"] == exports and exports and len(set(exports)) == len(exports)
            assert record["passed"] is True and record["exit"] == 0 and record["diagnostics"] == []
            assert record["command"] == ["lean", "-j1", "--json", "-o", n + ".olean", n + ".lean"]
            hdr = source + b"\n"
            instrumented = hdr + "".join("#print axioms _root_." + d + "\n" for d in exports).encode()
            assert z.read("compiled/" + n + ".lean") == instrumented
            stdout = z.read(n + ".stdout")
            assert not z.read(n + ".stderr")
            actual = {}
            for line in stdout.splitlines():
                msg = json.loads(line)
                assert msg.get("severity") not in ("warning", "error")
                pos = msg.get("pos", {})
                idx = pos.get("line", 0) - hdr.count(b"\n") - 1
                if msg.get("severity") != "information" or pos.get("column") != 0 or not 0 <= idx < len(exports):
                    continue
                name = exports[idx]
                data = msg["data"]
                if data == "'" + name + "' does not depend on any axioms":
                    used = []
                else:
                    match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", data, re.S)
                    assert match and match[1] == name
                    used = [v.strip() for v in match[2].split(",") if v.strip()]
                assert name not in actual and set(used) <= ALLOWED
                actual[name] = used
            assert actual == record["axioms"] and set(actual) == set(exports)
            obj = z.read("compiled/" + n + ".olean")
            assert obj and sha(obj) == record["olean_sha256"]
            rows[n] = {"source_blob": blob, "source_sha256": sha(source), "command": record["command"],
                       "exit": 0, "axioms": actual, "stdout_sha256": sha(stdout),
                       "object_bytes": len(obj), "object_sha256": sha(obj)}
        numeric = json.loads(z.read("center-coverage.json"))
        study = original / ROOT / "center-coverage"
        proc = subprocess.run([sys.executable, "-I", str(study / "check_chain.py"), "--verify", str(study)],
                              capture_output=True, check=True)
        assert not proc.stderr and json.loads(proc.stdout) == numeric
        assert numeric["checked_boundaries"] == 126 and numeric["disjoint_transitions"] == 125
        assert numeric["individual_ticks"] == 101071 and numeric["allowed_observations"] == 254
        assert numeric["forbidden_tags"] == [12, 141] and numeric["last_observation"]["age"] == 101070
        assert numeric["penultimate_observation"]["age"] == 71645
    assert len(rows) == 35 and sum(len(row["axioms"]) for row in rows.values()) == 153
    verdict = {"run": RUN, "job": JOB, "artifact": ARTIFACT, "source": SOURCE, "members": 177,
               "zip_bytes": archive.stat().st_size, "archive_sha256": EXPECTED_SHA, "modules": 35,
               "exports": 153, "compiler": r["lean"], "new_kernel_run": False,
               "physical_result_checked_by_this_audit": False}
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps({**verdict, "checks": rows, "scan": numeric}, indent=2) + "\n")
    print("W51_COVERAGE_ORIGINAL " + json.dumps(verdict, sort_keys=True))


if __name__ == "__main__":
    main(*(Path(p).resolve() for p in sys.argv[1:]))
