"""Authenticate both original Lean receipts on the exact one-file clean submission."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import zipfile

HEAD = "6ebe27797618dc81873f5510f80019211833218c"
BASE = "e49b333098e13e030562f10232bcdb2367e9a9f8"
PRIOR_BASE = "25c248ed94754e6a5aefc04211cdee17c6ff7b8c"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
STEM = "Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.H1.R1"
TARGET = "reductions/" + STEM + ".lean"
THEOREM = "OMA.R_" + STEM.replace(".", "_") + ".main"
TYPE = "OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.H1"
SOURCE = "cf381178b133020fdce0be5f525184378f48ab8f4d56b0824d93d2d967b299ab"
BLOB = "5faaf8931f07309f938fdb2b4502770e2bfb41fe"
BRANCH = "batch/erdos128-vega13-light-part-001-e44c8466ba30"
JOB_HEAD = "5a62e453d5f65db7a15190dab2af8eda04071223"
RUN = 47511778527
OLD_ZIP = "a808cb76393237ce71f1cc812cd4e13e6fb627c28b9b7bb2df0a061157420809"
TOOLS = {"tools/check.sh": "28dd2e8934f27c1029a5b8a24637c8c8082c22171a6688e9ca36c373f9854fcf",
         "tools/lint.py": "177a1cef5ed2f5dee19bd66cac0d1c0d11e73b1f4c05aa939248cfd7462f9d0f"}

def need(condition, message):
    if not condition:
        raise ValueError(message)

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def receipt(path, zip_sha, expected):
    need(digest(path.read_bytes()) == zip_sha, "different original checker ZIP")
    with zipfile.ZipFile(path) as z:
        need(z.testzip() is None and len(z.namelist()) == len(set(z.namelist())), "invalid checker archive")
        lines = z.read("versions.txt").decode().splitlines()
        need(lines[0] == expected and lines[1] == FORMAL and LEAN in lines[2], "wrong pinned checker environment")
        hashes = {m[2]: m[1] for line in lines[3:] if (m := re.fullmatch(r"([0-9a-f]{64})  (.+)", line))}
        need(hashes == {TARGET: SOURCE, **TOOLS}, "incorrect source or checker digest")
        need(z.read("target.txt").decode().strip() == TARGET and z.read("exit-code.txt").strip() == b"0",
             "original source command failed")
        cmd = z.read("command.txt").decode().strip().split()
        need(len(cmd) == 4 and cmd[:3] == ["bash", "tools/check.sh", TARGET] and cmd[-1].endswith("/verdict.json"),
             "unexpected native command")
        for channel in ("check.stdout", "check.stderr"):
            z.getinfo(channel)
        lint = json.loads(z.read("lint.json"))
        raw = z.read("verdict.json")
        v = json.loads(raw)
        need(lint["ok"] is True and not lint["errors"] and v["verdict"] == "accepted" and v["ok"] is True
             and all(v.get(k) == lint.get(k) for k in ("file","theorem","target","hypotheses","prerequisite","type"))
             and v["file"] == TARGET and v["theorem"] == THEOREM and v["target"] == TYPE
             and v["type"] == "reduction" and len(v["hypotheses"]) == 4, "different original theorem")
        m = re.search(re.escape(THEOREM) + r"'? depends on axioms:\s*\[([^\]]*)\]", v["log"])
        need(m is not None and set(a.strip() for a in m[1].split(",")) <= {"propext", "Classical.choice", "Quot.sound"},
             "undeclared native proof axiom")
        if expected == HEAD:
            need(z.read("changed-paths.txt").decode().rstrip("\n") == "A\t" + TARGET and
                 z.read("fork-head-and-parent.txt").decode().split() == [HEAD, BASE], "wrong clean fork delta")
        else:
            need(json.loads(z.read("manifest.json"))[TARGET] == SOURCE, "wrong original source manifest")
        return raw, v, cmd

def verify(prior, clean, source, original_metadata, artifact_metadata):
    run = original_metadata
    art = artifact_metadata
    need(run["id"] == RUN and run["head_sha"] == JOB_HEAD and run["head_branch"] == "research/math-fleet/w113"
         and run["path"] == ".github/workflows/w113-clean-fork-root.yml" and run["conclusion"] == "success",
         "a successful original clean-fork workflow is required")
    need(art["workflow_run"]["id"] == RUN and art["name"] == "w113-clean-fork-root-" + HEAD
         and not art["expired"] and clean.stat().st_size == art["size_in_bytes"] and
         art["digest"].startswith("sha256:"), "unbound clean-fork artifact")
    raw = source.read_bytes()
    need(digest(raw) == SOURCE and hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest() == BLOB,
         "different published Lean bytes")
    _, old, _ = receipt(prior, OLD_ZIP, PRIOR_BASE)
    verdict, new, command = receipt(clean, art["digest"][7:], HEAD)
    need(all(new[k] == old[k] for k in ("file","type","target","theorem","hypotheses","imports","prerequisite")),
         "the clean theorem differs from the first passing verdict")
    entry = {"path": TARGET, "kind": "new exact reduction", "blob": BLOB, "sha256": SOURCE,
             "source": "verification/oma-publication/" + TARGET,
             "receipt": "verification/oma-publication/receipts/" + STEM + ".json",
             "receipt_sha256": digest(verdict), "checked_against": BASE, "clean_fork_head": HEAD,
             "formal_commit": FORMAL, "author_worker": "w113", "source_branch": "research/math-fleet/w113",
             "source_commit": "bfe6f1b15aeb59e0ad3142c4126d58065c4e4dc1",
             "source_path": "research/math-fleet/workers/w113/release/early-dependency/upstream-files/" + TARGET,
             "receipt_run": f"https://github.com/tharunekam/math-work/actions/runs/{RUN}",
             "receipt_zip_id": art["id"], "receipt_zip_sha256": art["digest"]}
    evidence = {"target": TARGET, "fulfilled": "native upstream checker accepted the one-file published fork",
                "fork_commit": HEAD, "fork_branch": BRANCH, "upstream_base": BASE, "source_sha256": SOURCE,
                "original_run": 47495300516, "original_zip": "sha256:"+OLD_ZIP,
                "clean_run": RUN, "clean_workflow_head": JOB_HEAD, "clean_artifact_id": art["id"],
                "clean_zip": art["digest"], "lean_commit": LEAN, "formal_commit": FORMAL,
                "theorem": THEOREM, "parent_type": TYPE, "hypotheses": 4, "command": command,
                "exit_code": 0, "verdict_sha256": digest(verdict), "log": new["log"]}
    return entry, evidence, verdict

if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    for field in ("first_zip", "clean_zip", "source", "run_json", "artifact_json", "output"):
        args.add_argument(field, type=Path)
    a = args.parse_args()
    entry, evidence, verdict = verify(a.first_zip, a.clean_zip, a.source, json.loads(a.run_json.read_bytes()),
                                      json.loads(a.artifact_json.read_bytes()))
    a.output.mkdir(exist_ok=True, parents=True)
    (a.output/"clean-verdict.json").write_bytes(verdict)
    for name, data in [("intake-entry.json",entry),("clean-fork-verification.json",evidence)]:
        (a.output/name).write_text(json.dumps(data, indent=2, ensure_ascii=False)+"\n")
