"""Verify hosted W138 descendants and prepare an ordinary signed-publisher archive overlay."""
import argparse
import json
import zipfile
from pathlib import Path

from followup import AXIOMS, CASE_LABELS, FORMAL, MATHLIB, PUBLISH, WORKER, checksum, git, oid, official, write_json

RUN = 47511091390
CHECK_HEAD = "96ee064acd074d4cc0c037a0d09c3c7fb60b0c63"
LABEL = {"inner": "nested", "ft-false": "ft-false", "ft-true": "ft-true", "ff": "ff", "tt": "tt"}
ACTIONS = f"https://github.com/tharunekam/math-work/actions/runs/{RUN}"


def verify_archive(path, metadata, job, expected, plan, strict_root):
    label = next(k for k,v in LABEL.items() if CASE_LABELS[v] == path)
    archive = strict_root / ("strict-" + label) / "checker.zip"
    raw = archive.read_bytes()
    assert metadata["workflow_run"]["id"] == RUN and metadata["workflow_run"]["head_sha"] == CHECK_HEAD
    assert job["run_id"] == RUN and job["status"] == "completed" and job["conclusion"] == "success"
    assert len(raw) == metadata["size_in_bytes"] and metadata["digest"] == "sha256:" + checksum(raw)
    with zipfile.ZipFile(archive) as z:
        sums = {}
        for line in z.read("SHA256SUMS").decode().splitlines():
            digest, member = line.split(maxsplit=1)
            member = member.removeprefix("./")
            assert member not in sums and checksum(z.read(member)) == digest
            sums[member] = digest
        assert set(sums) == set(z.namelist()) - {"SHA256SUMS"}
        plain = lambda n:z.read(n).decode().strip()
        source, receipt = z.read("submission.lean"), z.read("verdict.json")
        assert oid(source) == plain("source.blob") == expected["git_blob"]
        assert checksum(source) == expected["sha256"] == plain("proof.sha256").split()[0]
        assert len(source) == expected["bytes"] and 0 < len(source) <= 524288
        assert plain("job-state.txt") == "success" and plain("lint.exit") == plain("checker.exit") == "0"
        assert not plain("checker.log") and not plain("lint.stderr")
        assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in plain("lean-version.txt")
        head, formal, mathlib, source_head = plain("revisions.txt").split()
        assert [formal, mathlib, source_head] == [FORMAL, MATHLIB, CHECK_HEAD]
        assert plain("run-url.txt") == ACTIONS + "/attempts/1"
        verdict = official(receipt, path)
        assert "warning:" not in verdict["log"].lower() and verdict["target"] == expected["target"]
        assert verdict["prerequisite"] == expected["prerequisite"]
        parents = {n.removeprefix("prerequisites/"):oid(z.read(n)) for n in z.namelist() if n.startswith("prerequisites/")}
        assert parents == {Path(p).name:blob for p,blob in expected["prerequisite_blobs"].items()}
        ancestors = dict((s.split("\t")[1],s.split("\t")[0].split()[2]) for s in plain("ancestor-blobs.txt").splitlines())
        assert all(plan["canonical_tree_matches"].get(p)==v for p,v in ancestors.items()) and len(ancestors)==7
        command = plain("command.txt")
        assert command == f"bash /repo/tools/check.sh {path} /out/verdict.json"
        binding = {"run": RUN, "job": job["id"], "artifact": metadata["id"], "zip_sha256":checksum(raw),
                   "zip_bytes":len(raw), "source_sha256": checksum(source), "source_blob":oid(source),
                   "receipt_sha256":checksum(receipt), "receipt_blob":oid(receipt), "checker_exit":0,
                   "warnings":[], "allowed_axioms":sorted(AXIOMS),"target":expected["target"],"prerequisite":expected["prerequisite"],
                   "prerequisite_blobs":expected["prerequisite_blobs"],"seven_canonical_ancestors":ancestors,
                   "base":head,"formal":formal,"mathlib":mathlib,"source_head":source_head,"command":command}
        return source, receipt, binding


def main(args):
    plan = json.loads(args.plan.read_bytes())
    ready = json.loads(git(args.math, "show", f"{args.base}:{PUBLISH}/ready.json"))
    published_paths = {r["path"] for r in ready["files"]}
    artifacts = json.loads(args.artifacts.read_bytes())["artifacts"]
    jobs = json.loads(args.jobs.read_bytes())["jobs"]
    rows, evidence = [], {}
    archive_lookup = {a["name"]:a for a in artifacts}
    job_lookup = {j["name"]:j for j in jobs}
    for path in plan["row_order"]:
        expected = plan["inventory"][path]
        # These are the actual labels used in the five-job matrix, relative to its four-way reducer.
        tag = "R1" + path.split(".H3.R2.H1.R1",1)[1].removesuffix(".lean").replace(".","-")
        label = next(k for k,v in LABEL.items() if CASE_LABELS[v] == path)
        artifact = archive_lookup.get(f"w138-cases-{tag}-{CHECK_HEAD}-1")
        job = job_lookup.get("Verify " + tag)
        if artifact is None or job is None or job["conclusion"] != "success":
            continue
        assert (args.zips / ("strict-"+label) / "checker.zip").is_file(), "An authenticated artifact still needs downloading"
        source, receipt, slot = verify_archive(path,artifact,job,expected,plan,args.zips)
        assert path not in published_paths
        src = PUBLISH + "/" + path
        rec = PUBLISH + "/receipts/" + Path(path).stem + ".json"
        for rel, body in ((src,source),(rec,receipt)):
            target = args.out / "overlay" / rel
            target.parent.mkdir(parents=True,exist_ok=True)
            target.write_bytes(body)
        row = {"path":path,"kind":"new reduction" if path.startswith("reductions/") else "new proof",
               "blob":oid(source),"sha256":checksum(source),"source":src,"source_branch":"research/math-fleet/w138",
               "source_commit":CHECK_HEAD,"source_path":WORKER+"/case-replay/"+path,
               "receipt":rec,"receipt_sha256":checksum(receipt),"checked_against":slot["base"],"formal_commit":FORMAL,
               "checker_run":ACTIONS+"/job/"+str(job["id"]), "author_worker":"w138"}
        rows.append(row)
        evidence[path] = slot
    paths = [r["path"] for r in rows]
    pairs = [group for group in plan["new_pairs"] if set(group).issubset(paths)]
    staged = dict(ready, files=ready["files"]+rows, paired_submissions=ready["paired_submissions"]+pairs)
    write_json(args.out/"overlay"/PUBLISH/"ready.json",staged)
    missing = [p for p in plan["row_order"] if p not in paths]
    write_json(args.out/"intake.json",{"status":"STAGED","central_parent":args.base,"initial_submission":plan["signed_initial_submission"],
              "rows":rows,"paired_submissions":pairs,"evidence":evidence,"awaiting_exact_receipt":missing,
              "all_five_bind":not bool(missing),"earliest_and_upstream_reconciliation_required":True})
    print("exact accepted",len(rows),"paired declarations",len(pairs),"pending",len(missing))


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for flag in ("plan","artifacts","jobs","zips","math","out"):
        p.add_argument("--"+flag,type=Path,required=True)
    p.add_argument("--base",required=True)
    main(p.parse_args())
