"""Authenticate exact hosted proof evidence; never execute ZIP contents."""
from hashlib import sha256
import argparse
import json
from pathlib import Path
import re
import zipfile

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
TERMINALS = "verification/erdos1052/terminals-83-11/session-ccd4/"
BALANCE = "verification/erdos1052/registered-balance/session-ccd4/"
INITIAL = "verification/erdos1052/registered-start/session-ccd4/"

def require(ok, detail):
    if not ok:
        raise ValueError(str(detail))

def sha(data):
    return sha256(data).hexdigest()

def git_blob(data):
    import hashlib
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def authenticate(archive, entry):
    data = archive.read_bytes()
    require(len(data) == entry["size_in_bytes"], "ZIP length mismatch")
    require("sha256:" + sha(data) == entry["digest"], "ZIP digest mismatch")
    with zipfile.ZipFile(archive) as z:
        members = z.infolist()
        require(len(members) == len({m.filename for m in members}), "Duplicate ZIP names")
        require(sum(m.file_size for m in members) < 150_000_000, "Oversized evidence")
        require(all(not m.filename.startswith(("/", "\\")) and ".." not in Path(m.filename).parts
                    and "\\" not in m.filename for m in members), "Unsafe ZIP member")
        files = {m.filename: z.read(m) for m in members if not m.is_dir()}
    return files, {"id": entry["id"], "zip_sha256": sha(data), "bytes": len(data),
                   "members": {name: {"bytes": len(v), "sha256": sha(v)}
                               for name, v in files.items()}}

def check_terminals(files, candidate):
    original = candidate / TERMINALS
    q = json.loads((original / "request.json").read_bytes())
    require(json.loads(files["request.json"]) == q, "Wrong request")
    require(files["research-commit.txt"].decode().strip() == "598d9072cc524ffda9321497f5636b22acef57af",
            "Wrong verification harness")
    require(q["lean"] in files["lean-version.txt"].decode(), "Wrong compiler")
    trusted = {**q["checker_blobs"], **q["canonical_ancestors"]}
    manifest = json.loads(files["canonical-inputs.json"])
    require(set(manifest) == set(trusted), "Canonical input set changed")
    for path, blob in trusted.items():
        source = files["canonical-inputs/" + path]
        require(git_blob(source) == blob == manifest[path]["git_blob"], path)
        require(sha(source) == manifest[path]["sha256"] and len(source) == manifest[path]["bytes"], path)
    reports = []
    for i, row in enumerate(q["files"], 1):
        prefix = "file-" + str(i) + "/"
        def read(name):
            return files[prefix + name]
        def text(name):
            return read(name).decode().strip()
        source = read("source.lean")
        require(text("source-path.txt") == row["path"], "File path")
        require(text("commit.txt") == row["commit"] and text("parent.txt") == row["parent"],
                "Source chain")
        require(text("source-commit.txt") == "598d9072cc524ffda9321497f5636b22acef57af", "Harness")
        require(text("source.git-blob") == row["blob"] == git_blob(source), "Proof blob")
        require(text("source.sha256").split()[0] == row["sha256"] == sha(source), "Proof digest")
        require(text("exit-code.txt") == "0", "Checker exit")
        require("bash tools/check.sh " + row["path"] + " " in text("command.txt"), "Checker command")
        require(text("started.txt") <= text("finished.txt"), "Invalid timestamps")
        raw = read("verdict.json")
        archived = (original / "accepted" / ("case-" + str(row["case"])) / "verdict.json").read_bytes()
        require(raw == archived, "Logged verdict differs from raw archive bytes")
        require(source == (original / "accepted" / ("case-" + str(row["case"])) / "submitted.lean").read_bytes(),
                "Stored proof bytes differ")
        v = json.loads(raw)
        require(v["ok"] is True and v["errors"] == [] and v["verdict"] == "accepted", "Verdict")
        require((v["file"], v["target"], v["imports"], v["type"], v["theorem"]) ==
                (row["path"], row["target"], row["module"], "step", "OMA.solution"), "Wrong target")
        lines = v["log"].splitlines()
        require(lines.count("OMA guard: ok") == 1, "Missing/duplicate guard")
        marker = [i for i, t in enumerate(lines) if re.fullmatch(r"OMA_AUDIT_[0-9a-f]{32}", t)]
        require(len(marker) == 1, "Missing/ambiguous nonce")
        audit = " ".join(" ".join(lines[marker[0] + 1:]).split())
        m = re.fullmatch(r"'OMA\.solution' depends on axioms: \[([^\]]+)\]", audit)
        require(m and {a.strip() for a in m[1].split(",")} == ALLOWED, "Axiom gate")
        reports.append({"file": row["path"], "commit": row["commit"], "source_sha256": sha(source),
                        "exit": 0, "nonce": lines[marker[0]], "verdict_sha256": sha(raw),
                        "stored_verdict_matches_archive_exactly": True, "stored_source_matches": True,
                        "stdout_sha256": sha(read("stdout.log")), "stderr_sha256": sha(read("stderr.log"))})
    require(len(reports) == 2 and len({r["nonce"] for r in reports}) == 2, "Expected two unique audits")
    return {"proofs": reports, "canonical_inputs_rehashed": len(trusted)}

def check_research(files, candidate, label, count):
    prefix = BALANCE if label == "balance" else INITIAL
    filename = "balance-receipt.json" if label == "balance" else "initial-state-receipt.json"
    report = json.loads(files[filename])
    expected = json.loads((candidate / prefix / "accepted/receipt.json").read_bytes())
    require(report == expected, "Archived report differs from logged receipt")
    require(report["accepted"] is True and report["exact_signature_preserved"] is True, "Result")
    require(len(report["modules"]) == count and len(report["commands"]) == 2 * count, "Counts")
    for m in report["modules"]:
        name = m["name"]
        data = files["sources/" + name + ".lean"]
        require(sha(data) == m["source_sha256"] and git_blob(data) == m["source_git_blob"], name)
        commands = [c for c in report["commands"] if c["label"].startswith(name + ".")]
        require(len(commands) == 2 and commands[0]["label"] == name + ".compile" and
                commands[1]["label"] == name + ".kernel", name)
        require(commands[0]["command"] == ["lake", "env", "lean", "-j1", "-DElab.async=false",
                "-DwarningAsError=true", "-o", ".lake/build/lib/lean/" + name + ".olean", name + ".lean"], name)
        require(commands[1]["command"] == ["lake", "env", "leanchecker", "-v", name], name)
        for c in commands:
            require(c["exit"] == 0, c["label"])
            for stream in ["stdout", "stderr"]:
                require(sha(files[c["label"] + "." + stream]) == c[stream + "_sha256"], c["label"])
        require(files[name + ".kernel.stdout"].decode().splitlines() == ["replaying " + name],
                "Missing named kernel confirmation: " + name)
    axioms = report["axioms"]
    if label == "balance":
        require(len(axioms) == 8 and axioms["WitegBalance.kernel_strict"] == [], "Named audits")
        require(all(set(a) <= ALLOWED for a in axioms.values()), "Balance axiom gate")
        require(set(axioms["WitegRegisteredBalance.from_registered"]) == ALLOWED, "Balance target")
    else:
        require(report["theorem"] == "WitegRegisteredStart.initial_state" and set(axioms) == ALLOWED,
                "Initial-state target")
    return {"theorem": report["theorem"], "commands": 2 * count, "source_hashes": count,
            "streams_rehashed": 4 * count, "named_kernel_markers": count, "matches_archived_receipt": True,
            "native_object_hashes": "Runner-reported only; native object files are not in the ZIP."}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--candidate", type=Path, required=True)
    parser.add_argument("--archives", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    specs = json.loads((Path(__file__).resolve().parent / "archive-bindings.json").read_bytes())
    require(set(specs) == {"terminals", "balance", "initial"}, "Archive set")
    result = {}
    for label, item in specs.items():
        files, report = authenticate(args.archives / (label + ".zip"), item)
        if label == "terminals":
            report["checks"] = check_terminals(files, args.candidate)
        else:
            report["checks"] = check_research(files, args.candidate, label, 13 if label == "balance" else 16)
        result[label] = report
        print("CCD4_ARCHIVE_VERIFIED " + json.dumps({"label": label, "id": item["id"],
              "bytes": report["bytes"], "sha256": report["zip_sha256"],
              "member_count": len(report["members"]), "checks": report["checks"]}), flush=True)
    args.out.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")

if __name__ == "__main__":
    main()
