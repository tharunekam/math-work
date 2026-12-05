"""Authenticate a scoped GitHub Actions artifact against the published W40 one-file checker request."""
import argparse
import gzip
from hashlib import sha256
import json
import lzma
from pathlib import Path
import zipfile

ROOT = Path(__file__).resolve().parent.parent
REPOSITORY = "tharunekam/math-work"

def digest(payload):
    return sha256(payload).hexdigest()

def read(path):
    return json.loads(path.read_bytes())

def require(condition, message):
    if not condition:
        raise ValueError(message)

def check_sources(files, packet, candidate, head):
    name = Path(packet["submission"]).name
    inputs = json.loads(files["candidate-inputs.json"])
    stage = json.loads(files["stage-provenance.json"])
    seed = json.loads(files["native-seed.json"])
    previous = read(ROOT/"hosted/native-lake/complete/stage-provenance.json")
    require(all(inputs[k] == v for k, v in packet.items()) and inputs["workspace_commit"] == head,
            "source request and runner commit do not match")
    archive = (candidate/packet["submission_xz"]).read_bytes()
    require(len(archive) == packet["submission_xz_bytes"] and digest(archive) == packet["submission_xz_sha256"],
            "candidate archive does not match request")
    source = lzma.decompress(archive)
    require(files[name] == source and len(source) == packet["submission_bytes"] and
            digest(source) == packet["submission_sha256"] == json.loads(files["expanded-source.json"])["sha256"],
            "materialized Lean input differs")
    require(seed["archive_sha256"] == packet["cache_sha256"] and seed["cache_commit"] == packet["cache_commit"]
            and seed["members"] == 287 and seed["matching_source_files"] == previous["source_files"],
            "native prerequisite provenance is inconsistent")
    require(stage["upstream"] == packet["upstream_base"] and stage["formal_conjectures"] == packet["formal_conjectures"]
            and stage["mathlib"] == packet["mathlib"] and stage["source_files"] == previous["source_files"]
            and stage["upstream_checker_sha256"] == packet["checker_sha256"] and "819816b2" in stage["toolchain"],
            "upstream checkout or formalization inputs differ")
    require(json.loads(files["lint.json"])["ok"], "upstream lint failed")

def check_runtime(files, packet):
    if "lake-no-build-recheck.json" in files and json.loads(files["lake-no-build-recheck.json"])["exit_code"]:
        for name in ["fresh-runner-native-rebuild.json", "fresh-runner-no-build-after-rebuild.json"]:
            require(json.loads(files[name])["exit_code"] == 0, "Lake failed to verify rebuilt prerequisites")
    if "batch-input.json" in files:
        i = json.loads(files["batch-input.json"])
        p = json.loads(files["scope-preflight.json"])
        require(i["request"] == packet and i["main_at"] == packet["upstream_base"] and
                i["checker_git_blob"] == packet["checker_git_blob"] and i["diff"] == "A\t" + packet["submission"],
                "clean batch input differs from the single requested file")
        require(p["cgroup"]["memory.max"] == str(packet["max_scope_bytes"]) and
                p["cgroup"]["memory.swap.max"] == str(packet["max_scope_swap_bytes"]) and p["bwrap_exit"] == 0,
                "sandbox preflight does not match upstream limits")
    if "scope-first.json" in files:
        c = json.loads(files["scope-first.json"])["counters"]
        require(c["memory.max"] == str(packet["max_scope_bytes"]) and
                c["memory.swap.max"] == str(packet["max_scope_swap_bytes"]), "observed checker scope differs")
    if "batch-result.json" in files:
        result = json.loads(files["batch-result.json"])
        require(result["command"][:3] == ["bash", "tools/batch_check.sh", "commit"], "unexpected checker command")
        verdict = result["verdict"]
        if verdict is not None:
            require(verdict == json.loads(files["verdict.json"]), "conflicting verdict records")
            if verdict["verdict"] == "accepted":
                require(verdict.get("theorem") == "OMA.solution" and result["scope"] and result["cap_marker"] and
                        not result["uncapped_marker"], "acceptance lacks the exact theorem or guarded scope")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ["candidate", "zip", "metadata", "output"]:
        parser.add_argument(name, type=Path)
    parser.add_argument("run", type=int)
    parser.add_argument("job", type=int)
    parser.add_argument("head")
    args = parser.parse_args()
    packet = read(args.candidate/"official-request.json")
    meta = read(args.metadata)
    raw = args.zip.read_bytes()
    require(meta["workflow_run"]["id"] == args.run and meta["workflow_run"]["head_sha"] == args.head,
            "artifact is attached to a different run")
    require(meta["digest"] == "sha256:" + digest(raw) and meta["size_in_bytes"] == len(raw),
            "GitHub archive digest or byte length differs")
    require(packet["max_scope_bytes"] == 6*2**30 and packet["max_scope_swap_bytes"] == 0,
            "expected whole-file upstream six-GiB no-swap checker")
    with zipfile.ZipFile(args.zip) as archive:
        names = [name for name in archive.namelist() if not name.endswith("/")]
        require(len(names) == len(set(names)) and all(Path(n).name == n and n not in (".","..") for n in names),
                "unexpected or duplicate artifact filename")
        files = {n: archive.read(n) for n in names}
    target = Path(packet["submission"]).name
    if target in files:
        check_sources(files, packet, args.candidate, args.head)
    check_runtime(files, packet)
    args.output.mkdir(exist_ok=True, parents=True)
    for name, data in files.items():
        if name in (target, "mathlib-cache.log"):
            continue
        if name.endswith((".jsonl", ".log")) and len(data)>64000:
            (args.output/(name+".gz")).write_bytes(gzip.compress(data,mtime=0))
        else:
            (args.output/name).write_bytes(data)
    receipt = dict(repository=REPOSITORY, run=args.run, job=args.job, head_sha=args.head, artifact_id=meta["id"],
                   archive_sha256=digest(raw), archive_bytes=len(raw), member_sha256={k:digest(v) for k,v in files.items()})
    (args.output/"github-artifact.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print("Verified",meta["name"],meta["id"],receipt["archive_sha256"])

if __name__ == "__main__":
    main()
