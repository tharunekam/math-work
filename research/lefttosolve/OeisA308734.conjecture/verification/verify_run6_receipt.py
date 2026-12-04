"""Replay the A308734 auxiliary receipt against the archived job log and sources."""

import base64
import hashlib
import json
import re
from pathlib import Path


HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent
REPO_PATH = "research/lefttosolve/OeisA308734.conjecture/formal/"
LOG_SHA = "496f33afc9b6a16c9b80b963fb9ec66ea1037cdfc5685b7296e18237f3226a6d"
RECEIPT_SHA = "faf64d5017ac7b7cf1aaf1c2aba33ae113f72da88c6635e958b3d88e0775c426"
ENV = {
    "repository": "tharunekam/math-work",
    "commit": "22da630edb0ad5e49fe3517693910bca8e52da91",
    "run_id": "47286518860",
    "attempt": "1",
    "formal_commit": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
    "mathlib_commit": "0df444a360eaa60ab8c11dca51a86af692955474",
    "lean_commit": "819816b2e0a3bf405af45ae5c7af2491d8f5bee6",
    "lean_archive_sha256": "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235",
    "manifest_sha256": "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9",
    "target": "OeisA308734.conjecture",
    "full_problem_proved": False,
    "result": "standalone_compile_and_axiom_checks_passed",
}
SOURCES = {
    "FourAdic": (
        "ab6ed5dc664298ea817d23f4e0ea1cada82296d26d43bfd74d8ceeadee0200a3", 4832,
        ["four_mul_iff", "eight_mul_iff", "positive_four_power_iff", "power_of_four_boundary"],
    ),
    "WitnessCheck": (
        "da4eacadde83474183cfda1b48ce9c52fac1758e75db8ee51ff3f1a834a54321", 2627,
        ["witness_iff", "checkFrom_sound", "interval_iff"],
    ),
    "PrimeSquareLift": (
        "0d4642fda9ede4cb45b0f7d194e2077c4cfd5a41b536ba09f1ed44db6cd6030b", 2665,
        ["prime_square_norm_lift"],
    ),
    "OffsetBarrier": (
        "956e9b88436ed9a6949a5af0550c7b0e430635636d43c3c3ffed9a85be9de636", 6003,
        ["exists_represented_gap", "restricted_offsets_unbounded"],
    ),
}


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def main():
    log_bytes = (HERE / "run6-job.log").read_bytes()
    require(hashlib.sha256(log_bytes).hexdigest() == LOG_SHA, "job log SHA-256")
    log = log_bytes.decode("utf-8")
    # Anchoring at a runner timestamp excludes the echoed workflow script.
    payloads = re.findall(r"^\S+Z HELPER_RECEIPT_BASE64:([A-Za-z0-9+/=]+)$", log, re.M)
    digests = re.findall(r"^\S+Z HELPER_RECEIPT_SHA256:([0-9a-f]{64})$", log, re.M)
    require(len(payloads) == 1 and digests == [RECEIPT_SHA], "receipt envelope")
    raw = base64.b64decode(payloads[0], validate=True)
    require(hashlib.sha256(raw).hexdigest() == RECEIPT_SHA, "decoded receipt SHA-256")
    require(raw == (HERE / "run6-receipt.json").read_bytes(), "archived receipt differs")
    receipt = json.loads(raw)
    require(all(receipt[k] == v for k, v in ENV.items()), "identity or environment")
    compiler = f"Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit {ENV['lean_commit']}, Release)"
    require(compiler in log, "compiler version output")
    require("lake-manifest.json: OK" in log and "lean-4.33.1-linux.tar.zst: OK" in log,
            "manifest and toolchain checksum output")

    modules = {m["path"]: m for m in receipt["modules"]}
    require(len(modules) == len(receipt["modules"]) == len(SOURCES), "module count")
    compiled = re.findall(r"^\S+Z Compiled (\w+\.lean) \(exit 0, SHA-256 ([0-9a-f]{64})\)$",
                          log, re.M)
    require(len(compiled) == len(SOURCES), "raw compiler success count")
    outputs = re.findall(r"^\S+Z '(A308734Research\.\w+)' depends on axioms: \[([^\]]*)\]$",
                         log, re.M)
    axioms = dict(outputs)
    require(len(axioms) == len(outputs) == 10, "raw axiom output count or duplicate")
    for name, (digest, size, short_names) in SOURCES.items():
        filename = name + ".lean"
        mod = modules[REPO_PATH + filename]
        src = (PROJECT / "formal" / filename).read_bytes()
        require(len(src) == mod["bytes"] == size, filename + " byte count")
        require(hashlib.sha256(src).hexdigest() == mod["sha256"] == digest, filename + " SHA-256")
        require(mod["compile_exit"] == 0 and (filename, digest) in compiled, filename + " compile")
        names = {"A308734Research." + n for n in short_names}
        require(mod["declarations"].keys() == names, filename + " declaration list")
        for decl in names:
            audit = mod["declarations"][decl]
            expected = ["propext"]
            if decl != "A308734Research.witness_iff":
                expected += ["Classical.choice", "Quot.sound"]
            require(audit["audit_exit"] == 0, decl + " exit code")
            require(audit["axioms"] == axioms[decl].split(", ") == expected, decl + " axioms")
    print(f"Matched {len(compiled)} compiled sources, {len(outputs)} axiom reports, and the "
          f"{len(raw)}-byte receipt. SHA-256 {RECEIPT_SHA}")


if __name__ == "__main__":
    main()
