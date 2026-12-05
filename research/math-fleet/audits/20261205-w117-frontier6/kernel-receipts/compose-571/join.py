"""Join two physical authenticated Lean archives and two earlier sparse case modules."""
from pathlib import Path
import hashlib
import io
import json
import os
import re
import shutil
import subprocess
import sys
import tarfile
import time
import zipfile

FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
INPUTS = [
    (15951098231, 47539643747, "c68e6454865b55ee495c627557c7bda7ed44746e",
     "1c8ccf5c28549ff834a43438216b81fa57ec5123f596baad66dfb1033b6edec5",
     "source-objects.tgz", "source_object_sha256", "object_archive_sha256", 736),
    (15945771503, 47539334388, "cd9b83afec07dd0669af6d51eb8462d5fc9fa3b0",
     "e44ad3ac0717b2e18365a359fa1d45224b9593a056acf6ddc7d162c33ba13548",
     "kernel-sources-and-objects.tar.gz", "hashes", "objects_sha256", 34),
]

def sha(data):
    return hashlib.sha256(data).hexdigest()

def read(*cmd, cwd=None):
    return subprocess.check_output(cmd, cwd=cwd, text=True).strip()

def fetch_artifact(spec, formal, common):
    aid, run, head, digest, member, hashes_key, archive_key, count = spec
    uri = f"repos/tharunekam/math-work/actions/artifacts/{aid}"
    metadata = json.loads(read("gh", "api", uri))
    assert metadata["workflow_run"]["id"] == run
    assert metadata["workflow_run"]["head_sha"] == head
    assert metadata["digest"] == "sha256:"+digest
    buffer = subprocess.check_output(["gh", "api", uri+"/zip"])
    assert sha(buffer) == digest and len(buffer) == metadata["size_in_bytes"]
    shared = []
    with zipfile.ZipFile(io.BytesIO(buffer)) as z:
        report = json.loads(z.read("verified.json"))
        assert report["formal"] == FORMAL and report["mathlib"] == MATHLIB and LEAN in report["lean"]
        assert report.get("head", report.get("source")) == head
        assert report["whole_H4_proved"] is False and len(report["modules"]) == count
        inner = z.read(member)
        assert sha(inner) == report[archive_key]
        expected = report[hashes_key]
        assert len(expected) == 2*count
        with tarfile.open(fileobj=io.BytesIO(inner), mode="r:gz") as tar:
            found = set()
            for obj in tar.getmembers():
                if not obj.isfile():
                    continue
                n = obj.name
                assert n == Path(n).name and n in expected and n not in found
                found.add(n)
                blob = tar.extractfile(obj).read()
                actual = sha(blob)
                assert expected[n] == actual
                if n in common:
                    if n.endswith(".lean") and common[n] != actual:
                        raise ValueError("different canonical source for shared module "+n)
                    shared.append({"name": n, "prior": common[n], "candidate": actual})
                else:
                    (formal/n).write_bytes(blob)
                    common[n] = actual
            assert found == set(expected)
    return {"artifact": aid, "run": run, "source": head, "digest": digest,
            "archived_modules": count, "inner_sha256": sha(inner), "common": shared}

def main():
    here = Path(__file__).resolve().parent
    frozen, formal, out = map(lambda v: Path(v).resolve(), sys.argv[1:4])
    out.mkdir(parents=True, exist_ok=True)
    assert read("git", "rev-parse", "HEAD", cwd=formal) == FORMAL
    assert read("git", "rev-parse", "HEAD", cwd=formal/".lake/packages/mathlib") == MATHLIB
    version = read("lean", "--version", cwd=formal)
    assert LEAN in version and "4.33.1" in version
    common = {}
    authenticated = [fetch_artifact(spec, formal, common) for spec in INPUTS]
    sparse = {}
    for i in [467, 468]:
        filename = f"SparseCase{i}.lean"
        receipt = (frozen/f"case-{i}.receipt").read_text()
        raw = (frozen/filename).read_bytes()
        assert f"run=47496968809" in receipt and "exit_status=0" in receipt
        assert sha(raw)+"  "+filename in receipt
        assert "depends on axioms: [propext, Classical.choice, Quot.sound]" in receipt
        (formal/filename).write_bytes(raw)
        sparse[i] = sha(raw)
    module = "W117AuxiliaryCoverage"
    shutil.copyfile(here/(module+".lean"), formal/(module+".lean"))
    env = dict(os.environ)
    env["LEAN_PATH"] = str(formal)+os.pathsep+read("lake", "env", "printenv", "LEAN_PATH", cwd=formal)
    records = []
    for name in ["SparseCase467", "SparseCase468", module]:
        cmd = ["lean", "-DwarningAsError=true", "-Dexponentiation.threshold=512", "-j1",
               "-s", "65536", "-o", name+".olean", name+".lean"]
        started = time.monotonic()
        p = subprocess.run(cmd, cwd=formal, env=env, capture_output=True, text=True)
        log = p.stdout+p.stderr
        (out/(name+".log")).write_text(log)
        print(name, p.returncode, log, flush=True)
        if p.returncode or re.search(r"warning:|error:|sorryAx|Lean\.ofReduceBool", log):
            raise RuntimeError(name+" failed ordinary Lean")
        laws = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log)
        assert laws and all({x.strip() for x in axioms.split(",")} <= {"propext","Classical.choice","Quot.sound"} for _, axioms in laws)
        if name == module:
            assert [q.split(".")[-1] for q, _ in laws] == ["auxiliary_excludes","unsat_of_remaining_after"]
        source = (formal/(name+".lean")).read_bytes()
        obj = (formal/(name+".olean")).read_bytes()
        records.append(dict(module=name,cmd=cmd,elapsed_seconds=round(time.monotonic()-started,3),
                            exit=p.returncode,stdout=log,source_sha256=sha(source),olean_sha256=sha(obj)))
        for suffix in ["lean","olean"]:
            shutil.copyfile(formal/(name+"."+suffix),out/(name+"."+suffix))
    report = dict(head=os.environ["GITHUB_SHA"], formal=FORMAL, mathlib=MATHLIB,
                  lean=version, inputs=authenticated, frozen_sources=sparse, records=records,
                  auxiliary_distinct=63, additional_to_primary_529=42, whole_H4_proved=False)
    (out/"verified.json").write_text(json.dumps(report,indent=2)+"\n")

if __name__ == "__main__":
    main()
