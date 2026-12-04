"""Validate one supplemental build artifact against its own unabridged command receipts."""
import argparse
import hashlib
import io
import json
import re
import tarfile
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def fail_if(condition, message):
    if condition:
        raise ValueError(message)


def safe_name(name):
    path = Path(name)
    return str(path) == name and not path.is_absolute() and ".." not in path.parts


def verify(folder, manifest, request, base_folder):
    repo = "tharunekam/math-work"
    run = 47441142059
    head = "7c52df25e86868ff401457f8838751c24b3cd7e2"
    compiler = "e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550"
    metadata = json.loads((folder / "artifact-meta.json").read_bytes())
    job = json.loads((folder / "job-meta.json").read_bytes())
    raw = (folder / "artifact.zip").read_bytes()
    fail_if(metadata["workflow_run"]["id"] != run or metadata["workflow_run"]["head_sha"] != head
            or metadata["digest"] != "sha256:" + sha(raw) or metadata["size_in_bytes"] != len(raw)
            or job["run_id"] != run or job["head_sha"] != head or job["conclusion"] != "success",
            "Workflow, job or ZIP identity differs")
    mode = folder.name
    artifact_name = "gap112-" + (("leaves-" + str(run) + "-" + mode[7:]) if mode.startswith("leaves-")
                                 else mode + "-" + str(run))
    fail_if(metadata["name"] != artifact_name, "Unexpected artifact name")
    expected_job = "prepare" if mode == "base" else "link" if mode == "final" else "leaves (" + mode[7:] + ")"
    fail_if(job["name"] != expected_job, "Unexpected producer job")
    stem = "linked-theorem" if mode == "final" else mode
    with ZipFile(io.BytesIO(raw)) as z:
        names = z.namelist()
        fail_if(len(set(names)) != len(names) or any(not safe_name(n) for n in names), "Invalid ZIP entries")
        runtime = json.loads(z.read("runtime.json"))
        fail_if(runtime["packages"] != request["runtime"]["packages"] or
                runtime["formal_commit"] != request["formal_commit"] or runtime["binary_sha256"] != compiler or
                request["runtime"]["lean_compiler_commit"] not in runtime["version"], "Unexpected runtime")
        desc = json.loads(z.read(stem + ".json"))
        tar_bytes = z.read(stem + ".tar.gz")
        fail_if(desc["archive_sha256"] != sha(tar_bytes) or desc["head"] != head or int(desc["run"]) != run
                or int(desc["attempt"]) != job["run_attempt"], "Published tar or producer identity differs")
        with tarfile.open(fileobj=io.BytesIO(tar_bytes), mode="r:gz") as t:
            members = t.getmembers()
            fail_if(len(members) != len(desc["files"]) or len({m.name for m in members}) != len(members),
                    "Archive member count differs")
            for m in members:
                fail_if(not m.isfile() or not safe_name(m.name) or m.name not in desc["files"], "Invalid tar member")
                h = hashlib.sha256()
                with t.extractfile(m) as f:
                    for data in iter(lambda: f.read(1024*1024), b""):
                        h.update(data)
                fail_if(h.hexdigest() != desc["files"][m.name], "Tar member bytes changed")
            if mode == "base":
                fail_if(json.load(t.extractfile("source-manifest.json")) != manifest, "Source manifest differs")
                for row in manifest["modules"]:
                    name = row["module"].replace(".", "/")
                    fail_if(desc["files"].get(name + ".lean") != row["module_source_sha256"], "Source identity differs")
                    if row["original_path"].startswith("reductions/"):
                        fail_if(".lake/build/lib/lean/" + name + ".olean" not in desc["files"], "Missing reduction")
                fail_if(desc["files"].get("Green14Gap112.lean") != manifest["assembly_sha256"], "Wrong linked theorem")
            else:
                base = json.loads((base_folder / "audited-receipt.json").read_bytes())
                fail_if(desc["base_sha256"] != base["tar_sha256"], "Base lineage differs")
        invocations = {}
        for name in names:
            if name.endswith(".invocation.json"):
                label = name.removesuffix(".invocation.json")
                record = json.loads(z.read(name))
                fail_if(record["exit_code"] != 0 or not record["cwd"].endswith("/math-work/math-work/formal"),
                        "Command failed or ran elsewhere")
                fail_if(label + ".stdout" not in names or label + ".stderr" not in names, "Missing command output")
                invocations[label] = record
        notes = {}
        if mode == "base":
            builds = [r["argv"][2:] for k, r in invocations.items() if k.startswith("reductions-")]
            actual = [m for nameset in builds for m in nameset]
            wanted = [r["module"] for r in manifest["modules"] if r["original_path"].startswith("reductions/")]
            fail_if(sorted(actual) != sorted(wanted) or len(actual) != 19, "Reduction build matrix differs")
            notes["compiled_reductions"] = 19
            notes["source_case_count"] = 56
        elif mode.startswith("leaves-"):
            cases = desc["receipts"]
            exact = {r["original_receipt"]: r for r in manifest["modules"] if r["original_path"].startswith("proofs/")}
            fail_if(len(cases) != 7 or len(set(cases)) != 7 or not set(cases) <= exact.keys(), "Wrong leaf set")
            for n in cases:
                case = "Case" + str(n)
                mod = exact[n]["module"].replace(".", "/")
                cmd = invocations[case]["argv"]
                fail_if(cmd[:4] != ["lake","env","lean","-o"] or not cmd[4].endswith("/" + mod + ".olean")
                        or cmd[5:] != [mod + ".lean"] or ".lake/build/lib/lean/" + mod + ".olean" not in desc["files"],
                        "Leaf compile command or output differs")
            notes["compiled_case_receipts"] = cases
        elif mode == "final":
            verdict = json.loads(z.read("assembly-verdict.json"))
            fail_if(verdict["target"] != manifest["final_target"] or verdict["theorem"] != manifest["final_theorem"] or
                    verdict["source_sha256"] != manifest["assembly_sha256"] or verdict["kernel_replay_exit"] != 0 or
                    verdict["axioms"] != ["Classical.choice","Quot.sound","propext"] or
                    desc["files"][".lake/build/lib/lean/Green14Gap112.olean"] != verdict["assembly_olean_sha256"],
                    "Final theorem identity differs")
            fail_if(invocations["replay-final-module"]["argv"] != ["lake","env","leanchecker","Green14Gap112"],
                    "Final kernel replay command differs")
            fail_if(invocations["final-theorem"]["argv"] != ["lake","env","lean","--json","Green14Gap112Audit.lean"],
                    "Final axiom audit command differs")
            messages = [json.loads(line) for line in z.read("final-theorem.stdout").splitlines() if line.strip()]
            def located(row, line):
                pos = row.get("pos", {})
                return (row.get("fileName") == "Green14Gap112Audit.lean" and row.get("severity") == "information"
                        and not row.get("caption") and pos.get("line") == line and pos.get("column") == 0)
            nonce = verdict["audit_nonce"]
            positions = [i for i,r in enumerate(messages) if located(r,3) and r.get("data") == nonce]
            fail_if(not re.fullmatch(r"GAP112_[a-f0-9]{32}", nonce) or len(positions) != 1 or
                    any(r.get("severity") == "error" for r in messages), "Raw final audit identity differs")
            reports = [r for r in messages[positions[0]+1:] if re.search(r"depends? on (any )?axioms", r.get("data",""))]
            fail_if(len(reports) != 1 or not located(reports[0],4), "Raw final axiom report location differs")
            match = re.fullmatch(r"'OMA\.Green14Gap112' depends on axioms:\s*\[([^\]]*)\]", reports[0]["data"].strip())
            fail_if(not match or sorted(x.strip() for x in match[1].split(",")) != verdict["axioms"],
                    "Raw final axiom set differs")
            leaves = []
            for shard in desc["shard_artifacts"]:
                prior = json.loads((base_folder.parent / ("leaves-" + str(shard["shard"])) / "audited-receipt.json").read_bytes())
                fail_if(prior["tar_sha256"] != shard["archive_sha256"] or
                        prior["compiled_case_receipts"] != shard["receipts"], "Referenced leaf archive differs")
                leaves.extend(shard["receipts"])
            fail_if(len(leaves) != 56 or len(set(leaves)) != 56, "Incomplete final leaf set")
            notes["kernel_verdict"] = verdict
            (folder / "linked-theorem.tar.gz").write_bytes(tar_bytes)
        with ZipFile(folder / "command-receipts.zip", "w", compression=ZIP_DEFLATED) as compact:
            for name in sorted(names):
                if not name.endswith(".tar.gz"):
                    info = ZipInfo(name, date_time=(1980,1,1,0,0,0))
                    info.compress_type = ZIP_DEFLATED
                    compact.writestr(info, z.read(name))
    result = {"repository": repo, "run": run, "head": head, "job": job["id"], "attempt": job["run_attempt"],
              "artifact_id": metadata["id"], "github_zip_sha256": sha(raw), "tar_sha256": desc["archive_sha256"],
              "verified_tar_members": len(desc["files"]), "runtime": runtime, "all_command_exits": 0,
              "command_count": len(invocations), "command_receipts_sha256": sha((folder / "command-receipts.zip").read_bytes()),
              "supplemental_modular_build": True, **notes}
    (folder / "audited-receipt.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"job": job["id"], "mode": mode, "tar_members": len(desc["files"]), "commands": len(invocations)}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("folder", "manifest", "request", "base"):
        parser.add_argument("--" + key, required=True, type=Path)
    args = parser.parse_args()
    verify(args.folder, json.loads(args.manifest.read_bytes()), json.loads(args.request.read_bytes()), args.base)
