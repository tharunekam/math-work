"""Materialize an inert, digest-bound paired intake from the two authenticated hosted artifacts."""
import argparse
import hashlib
import json
import re
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CENTRAL = "da71692b866a09ef77c65064233f932653004a35"
FAST = "ca31c7733f8886b1c5c0b011fd42086a99e12ca8"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
PARENT = "Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H3.R2"
FOUR = PARENT + ".H1.R1"
ROOT_PATH = "verification/oma-publication"
ARCHIVES = {
    "reduction": (47505745195, 145629503309, 15928462359, "c8c69227a1d68ec78c2c7382d5e2b0240fa8c92cf53c1209a7eed3248a48809d", "reducer.verdict.json", "reduction.lean", "93037afbd6ba1cc74bfe7ab82ed2269b5133abd1"),
    "tf": (47508679096, 145638702278, 15928134231, "71f071ab28f71b2effac83cd67fb589b7189002fc0fddfcaa0e93449296ef0f2", "verdict.json", "submission.lean", "949eb940fb7425b3d0ae38d5492bc46b78e524b3"),
}
EXPECTED = ["reductions/" + FOUR + ".lean", "proofs/" + FOUR + ".H3.lean"]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def digest(content):
    return hashlib.sha256(content).hexdigest()


def blob(content):
    return hashlib.sha1(b"blob " + str(len(content)).encode() + bytes([0]) + content).hexdigest()


def write_json(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n")


def materialize(archive_root, baseline_path, out):
    overlay = out / "overlay"
    ready = json.loads(baseline_path.read_bytes())
    old_paths = {row["path"]: row for row in ready["files"]}
    if any(path in old_paths for path in EXPECTED):
        raise ValueError("An existing archive intake already occupies at least one requested filename")
    rows, evidence, inputs = [], {}, {}
    for i, (kind, entry) in enumerate(ARCHIVES.items()):
        run, job, aid, checksum, verdict_name, lean_name, wanted_blob = entry
        archive = archive_root / kind / "checker.zip"
        assert digest(archive.read_bytes()) == checksum
        with zipfile.ZipFile(archive) as z:
            raw, official = z.read(lean_name), z.read(verdict_name)
            verdict = json.loads(official)
            rel = verdict["file"]
            assert rel == EXPECTED[i] and blob(raw) == wanted_blob
            assert verdict["ok"] is True and verdict["verdict"] == "accepted" and not verdict["errors"]
            assert "warning:" not in verdict["log"].lower()
            ax = re.search(r"depends on axioms:\s*\[([^\]]*)\]", verdict["log"])
            assert ax and {p.strip() for p in ax[1].split(",")} == AXIOMS
            if kind == "reduction":
                parent = "reductions/" + PARENT + ".lean"
                assert verdict["prerequisite"] == parent and len(verdict["hypotheses"]) == 4
                receipt = json.loads(z.read("receipt.json"))
                assert receipt["reduction_sha256"] == digest(raw) and receipt["reduction_verdict_sha256"] == digest(official)
                assert len(receipt["leaves"]) == 4
                cmd = next(v for v in receipt["commands"] if v["command"][0:2] == ["bash", "tools/check.sh"])
                exit_code = cmd["exit"]
                assert not z.read(cmd["stderr"]).strip() and not z.read(cmd["stdout"]).strip()
                command = cmd["command"]
                base = receipt["canonical"]
            else:
                assert verdict["prerequisite"] == EXPECTED[0]
                assert z.read("source.blob").decode().strip() == wanted_blob
                assert z.read("prerequisites/" + Path(EXPECTED[0]).name) == (overlay / ROOT_PATH / EXPECTED[0]).read_bytes()
                exit_code = int(z.read("checker.exit"))
                assert not z.read("checker.log").strip()
                command = z.read("command.txt").decode().strip()
                base, formal, mathlib, source = z.read("revisions.txt").decode().split()
                assert [formal, mathlib, source] == [FORMAL, MATHLIB, FAST]
                for line in z.read("ancestor-blobs.txt").decode().splitlines():
                    meta, path = line.split("\t")
                    inputs[path] = meta.split()[-1]
            assert exit_code == 0
        source_path = ROOT_PATH + "/" + rel
        receipt_path = ROOT_PATH + "/receipts/" + Path(rel).stem + ".json"
        for path, value in [(source_path, raw), (receipt_path, official)]:
            dest = overlay / path
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(value)
        row = {"path":rel, "kind":"new reduction" if i == 0 else "new exact proof", "blob":wanted_blob,
               "sha256":digest(raw), "source":source_path, "source_branch":"research/math-fleet/w138",
               "source_commit":FAST, "source_path":"research/math-fleet/workers/w138/fast/" + rel,
               "receipt":receipt_path, "receipt_sha256":digest(official), "checked_against":base,
               "formal_commit":FORMAL, "checker_run":f"https://github.com/tharunekam/math-work/actions/runs/{run}",
               "author_worker":"w138"}
        rows.append(row)
        evidence[rel] = {"receipt_git_blob":blob(official),"source_bytes":len(raw),"job":job,"command":command,
                         "exit_code":exit_code, "axioms":sorted(AXIOMS),"verdict_member":verdict_name,
                         "source_member":lean_name,"artifact_id":aid,"artifact_zip_sha256":checksum,
                         "artifact_url":f"https://nightly.link/tharunekam/math-work/actions/artifacts/{aid}.zip"}
    assert len(inputs) == 7 and inputs["reductions/" + PARENT + ".lean"] == "3462c696acc98632d11eea31cf014a0d1b1068fb"
    assert EXPECTED not in ready.get("paired_submissions",[])
    ready["files"].extend(rows)
    ready.setdefault("paired_submissions",[]).append(EXPECTED.copy())
    out_ready = overlay / ROOT_PATH / "ready.json"
    write_json(out_ready,ready)
    control_paths = set(EXPECTED)
    control_paths.update("proofs/" + PARENT + x + ".lean" for x in ["", ".H1", ".H1.R1.H1", ".H1.R1.H2", ".H1.R1.H4", ".H1.R1.H2.R1.H1", ".H1.R1.H2.R1.H2"])
    control_paths.update(["proofs/" + PARENT.rsplit(".R",1)[0] + ".lean", "reductions/" + FOUR + ".H2.R1.lean"])
    assert len(control_paths) == 11
    title = "[batch] Reduce the Erdős 107 seven-sign case and prove its true–false branch"
    metadata = {"status":"VERIFIED_STAGED_AWAITING_PUBLICATION_OWNER", "files":rows, "paired_submissions":[EXPECTED],
                "packet_scope":"four-way reduction plus its H3 proof; H1, H2 and H4 remain open",
                "checked_central_base":CENTRAL,"ready_before_blob":blob(baseline_path.read_bytes()),
                "ready_after_blob":blob(out_ready.read_bytes()), "approved_source_bank":FAST,
                "mathlib":MATHLIB,"formal_conjectures":FORMAL,"lean":"4.33.1","canonical_ancestors":inputs,
                "reconcile_before_filing":sorted(control_paths), "existing_owner":"w138-e107-finite-20261205t0841z",
                "supersession_guard":"Re-read the official site, GitHub, fork head and W138 owner before enrollment. The ordinary paired intake enforces member paths. The larger enclosure and alternative paths in this manifest require publisher reconciliation.",
                "fork_branch":"submit/w138-erdos107-four-cases-tf","fork_base":"c1354a8e1b374f54971c39521ecd21c2a18891b4",
                "upstream":"lefttosolve2/open-math-agents:main","submission_fork":"tharunekam/open-math-agents",
                "pr_title":title,"pr_body_file":"upstream-pr.md","evidence":evidence}
    release_file=ROOT / "inputs/worker-release.json"
    if release_file.exists():
        release=json.loads(release_file.read_bytes())
        assert release["materialization_order"]==EXPECTED and not release["whole_parent_solved"]
        metadata.update(status=release["status"],release_commit="e7d3b5f407459d4d91da2b701354431ac044778b",worker_release_path="research/math-fleet/workers/w138/delivery/READY_FOR_PUBLISH.json",pr_title=release["pr_title"])
    write_json(out / "manifest.json",metadata)
    body = ("Agent: Codex\n\nThis batch splits the seven-sign Erdős 107 case on the orientations of triples "
            "(2,3,4) and (10,11,12). Its H3 proof closes the true–false branch. The other three hypotheses "
            "remain open. The proof and its exact prerequisite are filed together.\n\n"
            "| File | Problem | Lease |\n|---|---|---|\n")
    for row in rows: body += f"| `{row['path']}` | https://lefttosolve.com/p/{Path(row['path']).stem} | none |\n"
    body += ("\nThe stock checker accepted both files with Lean 4.33.1. Both axiom audits list "
             "propext, Classical.choice and Quot.sound.\n\n")
    for row in rows: body += f"- [{Path(row['path']).stem}]({row['checker_run']}/job/{evidence[row['path']]['job']})\n"
    (out / "upstream-pr.md").write_text(release["pr_body"] if release_file.exists() else body)
    print(json.dumps({"manifest":str(out / 'manifest.json'),"ready_rows_before":len(old_paths),"ready_rows_after":len(ready['files']),"member_blobs":[r['blob'] for r in rows]}))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--artifact-root",type=Path,default=ROOT.parent / "w138-split/official-current")
    cli.add_argument("--ready",type=Path,default=ROOT / "inputs/central-ready.json")
    cli.add_argument("--out",type=Path,default=ROOT / "staged")
    opt = cli.parse_args()
    materialize(opt.artifact_root,opt.ready,opt.out)
