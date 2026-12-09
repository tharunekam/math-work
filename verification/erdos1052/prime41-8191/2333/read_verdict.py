"""Check the source, registered target and toolchain in one official run."""

from hashlib import sha1, sha256
from pathlib import Path
import json
import re
import sys
from zipfile import ZipFile


def read_artifact(path):
    with ZipFile(path) as archive:
        entries = {Path(p).name: archive.read(p) for p in archive.namelist() if not p.endswith("/")}
    return entries


def read_receipt(mode, case_path, env_path, trigger, result_path):
    case = read_artifact(case_path)
    env = read_artifact(env_path)
    lint = json.loads(Path("lane8191/refined-lint.json").read_bytes())
    source = Path("2333-8191-adapter/fixed-v2-candidate.lean").read_bytes()
    digest = sha256(source).hexdigest()
    blob = sha1(b"blob " + str(len(source)).encode() + b"\0" + source).hexdigest()
    assert digest == "67a25b8b8cdb1a58e261ab8830a944cd1188f9ee57fc542d3c50edd240e1cb9e"
    assert blob == "0a6ef7f0e9f1d6b0b8980b5492c2088e8809af1b"
    verdict = json.loads(case["verdict.json"])
    pin = json.loads(env["bindings.json"])
    assert (pin["formal"], pin["mathlib"]) == ("9097e2f90e66d2f6244209cb1c07f7120d17ec53",
                                              "0df444a360eaa60ab8c11dca51a86af692955474")
    assert "4.33.1" in pin["lean"] and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in pin["lean"]
    if mode == "stock":
        assert case["submitted.lean"] == source
        binding = json.loads(case["bindings.json"])
        assert json.loads(case["parent-build.json"])["build_exit"] == 0
        assert binding["research_commit"] == trigger
        assert binding["source_blob"] == blob and binding["source_sha256"] == digest
        assert binding["canonical"] == pin["canonical"] == "1ec8bdb716e94de3250b015354b86fe1049e0102"
        assert binding["proof"] == lint["file"]
        exit_code = int(case["check.exit"])
        command = ["bash", "tools/check.sh", lint["file"], "result/h1/verdict.json"]
    else:
        assert mode == "clean"
        binding = json.loads(case["binding.json"])
        assert binding["head"] == pin["canonical"]
        assert binding["blob"] == blob and binding["sha256"] == digest
        assert binding["file"] == lint["file"]
        exit_code = int(case["exit"])
        command = json.loads(case["command.json"])
        assert command[:3] == ["/usr/bin/bash", "tools/check.sh", lint["file"]]
    for key in ["file", "target", "problem", "theorem", "polarity", "prerequisite"]:
        assert lint[key] == verdict[key], key
    assert exit_code == 0 and verdict["ok"] and verdict["verdict"] == "accepted", verdict
    assert "kernel accepted" in verdict["reason"] and "axioms within" in verdict["reason"]
    diagnostics = verdict.get("log", "")
    assert not re.search(r":\s*(?:warning|error):", diagnostics), diagnostics
    out = dict(status="accepted", run_trigger=trigger, source_bytes=len(source), proof_sha256=digest,
               git_blob=blob, command=command, exit=exit_code, environment=pin,
               binding=binding, verdict=verdict, case_archive_sha256=sha256(Path(case_path).read_bytes()).hexdigest(),
               environment_archive_sha256=sha256(Path(env_path).read_bytes()).hexdigest())
    Path(result_path).write_text(json.dumps(out, indent=2) + "\n")
    print(verdict["theorem"], verdict["verdict"], verdict["reason"], digest)


if __name__ == "__main__":
    read_receipt(*sys.argv[1:])
