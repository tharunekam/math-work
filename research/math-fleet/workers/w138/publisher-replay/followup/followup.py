"""Stage the five W138 descendants and replay the current publisher's prerequisite selection offline."""
import argparse
from hashlib import sha1, sha256
import importlib.util
import io
import json
import re
from pathlib import Path
import subprocess
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parent
CASE_REF = "ea78ba1bbaa6646d30694699553fc07113b6699d"
NESTED_REF = "55fe78918613f75ca749eb7db6af8ecc5fedb9ac"
WORKER = "research/math-fleet/workers/w138"
PUBLISH = "verification/oma-publication"
NESTED_ARCHIVE = f"{WORKER}/verified-gates/47505745206/artifact.zip"
ORIGINAL_ARCHIVE = f"{WORKER}/checks/stock-chain/StockProofTree.zip"
FOUR = "Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H3.R2.H1.R1"
OUTER_PATH = f"reductions/{FOUR}.lean"
INNER_PATH = f"reductions/{FOUR}.H2.R1.lean"
OUTER_BLOB = "93037afbd6ba1cc74bfe7ab82ed2269b5133abd1"
CASE_LABELS = {"nested": INNER_PATH, "ft-false": f"proofs/{FOUR}.H2.R1.H1.lean",
               "ft-true": f"proofs/{FOUR}.H2.R1.H2.lean", "ff": f"proofs/{FOUR}.H1.lean",
               "tt": f"proofs/{FOUR}.H4.lean"}
GIT_URL = "https://github.com/tharunekam/math-work/blob/"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def oid(data):
    return sha1(f"blob {len(data)}\0".encode() + data).hexdigest()


def checksum(data):
    return sha256(data).hexdigest()


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2) + "\n")


def module(filename):
    spec = importlib.util.spec_from_file_location("oma_followup_scheduler", filename)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


def official(raw, path):
    verdict = json.loads(raw)
    assert verdict["ok"] and verdict["verdict"] == "accepted" and not verdict["errors"]
    assert verdict["file"] == path
    match = re.search(r"depends on axioms:\s*\[([^\]]*)\]", verdict["log"])
    assert match and {v.strip() for v in match[1].split(",")} == AXIOMS
    return verdict


def select(pub, checked, canonical, priority=()):
    rows = [r for r in checked if r["path"] not in set(priority) and r["path"] not in canonical]
    staged = {r["path"] for r in rows}
    unblocked = [r for r in rows if not pub.waiting_for_prerequisite(r, canonical, staged)]
    return [r["path"] for r in pub.check_inputs(unblocked, canonical)]


def verify(args):
    out, repo = args.out, args.repo
    base = args.central
    trees = json.loads(git(repo, "show", f"{CASE_REF}:{WORKER}/case-replay/index.json"))
    book = json.loads(git(repo, "show", f"{CASE_REF}:{WORKER}/checks/stock-chain/StockProofTree.json"))
    original = git(repo, "show", f"{CASE_REF}:{ORIGINAL_ARCHIVE}")
    assert git(repo, "rev-parse", f"{CASE_REF}:{ORIGINAL_ARCHIVE}").decode().strip() == oid(original)
    nested = git(repo, "show", f"{NESTED_REF}:{NESTED_ARCHIVE}")
    assert git(repo, "rev-parse", f"{NESTED_REF}:{NESTED_ARCHIVE}").decode().strip() == oid(nested)
    publisher = git(repo, "show", f"{base}:tools/oma_publish.py")
    assert git(repo, "rev-parse", f"{base}:tools/oma_publish.py").decode().strip() == oid(publisher)
    with tempfile.TemporaryDirectory() as scratch:
        source_file = Path(scratch) / "oma_publish.py"
        source_file.write_bytes(publisher)
        pub = module(source_file)
    ready = json.loads(git(repo, "show", f"{base}:{PUBLISH}/ready.json"))
    existing = {r["path"] for r in ready["files"]}
    assert set(CASE_LABELS.values()).isdisjoint(existing)
    assert [OUTER_PATH, f"proofs/{FOUR}.H3.lean"] in ready["paired_submissions"]
    pairs = [[INNER_PATH, CASE_LABELS["ft-false"]]]
    inventory, selected, eligible, raw_baselines = {}, [], [], {}
    with zipfile.ZipFile(io.BytesIO(original)) as orig, zipfile.ZipFile(io.BytesIO(nested)) as gate:
        for label, path in CASE_LABELS.items():
            stem = Path(path).stem
            raw = git(repo, "show", f"{CASE_REF}:{WORKER}/case-replay/{path}")
            source = trees["sources"][path]
            assert len(raw) == source["bytes"] and len(raw) <= 524288
            assert checksum(raw) == source["sha256"] and oid(raw) == source["blob"]
            parent = trees["prerequisites"][path][-1]
            candidate = {"path": path, "prerequisite_path": parent}
            if path in pairs[0]:
                candidate["paired_paths"] = pairs[0]
            selected.append(candidate)
            row = {"path": path, "source_path": f"{WORKER}/case-replay/{path}", "source_commit": CASE_REF,
                   "source_url": f"{GIT_URL}{CASE_REF}/{WORKER}/case-replay/{path}",
                   "git_blob": oid(raw), "sha256": checksum(raw), "bytes": len(raw), "target": source["target"],
                   "prerequisite": parent, "prerequisite_blobs": {p: trees["sources"][p]["blob"] for p in trees["prerequisites"][path]}}
            dest = out / "sources" / path
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(raw)
            if label == "nested":
                receipt = gate.read("reducer.verdict.json")
                verdict = official(receipt, path)
                info = json.loads(gate.read("receipt.json"))
                assert raw == gate.read("reduction.lean")
                assert info["reduction_verdict_sha256"] == checksum(receipt)
                assert info["parent_reduction_sha256"] == trees["sources"][OUTER_PATH]["sha256"]
                assert info["formal_conjectures"] == FORMAL
                assert "warning:" not in verdict["log"] and verdict["prerequisite"] == parent
                command, = [c for c in info["commands"] if c["command"][:3] == ["bash","tools/check.sh",path]]
                assert command["exit"] == 0
                row["acceptance"] = {"status": "verified_exact", "run": 47505745206, "artifact": 15929775451,
                                     "receipt_sha256": checksum(receipt), "receipt_blob": oid(receipt),
                                     "command":command["command"], "exit":0, "archive":GIT_URL + NESTED_REF + "/" + NESTED_ARCHIVE}
                eligible.append(path)
                target = out / "exact-receipts" / (stem + ".json")
                target.parent.mkdir(parents=True,exist_ok=True)
                target.write_bytes(receipt)
            else:
                archive = orig.read(label + ".zip")
                assert checksum(archive) == book["archive_hashes"][label + ".zip"]
                with zipfile.ZipFile(io.BytesIO(archive)) as leaf:
                    old, receipt = leaf.read("submission.lean"), leaf.read("verdict.json")
                    old_v = official(receipt, path)
                    assert old_v["prerequisite"] == parent and old_v["target"] == source["target"]
                    assert int(leaf.read("checker.exit")) == 0
                    accepts = book["checked"][stem]
                    assert checksum(old) == accepts["source_sha256"] and checksum(receipt) == accepts["verdict_sha256"]
                    assert oid(raw) != oid(old)
                    baseline = {"run": accepts["run"], "artifact": accepts["artifact"], "archive": GIT_URL + CASE_REF + "/" + ORIGINAL_ARCHIVE,
                                "member": label + ".zip", "source_sha256": checksum(old), "source_blob": oid(old),
                                "verdict_sha256":checksum(receipt), "source_has_style_warnings":bool(accepts["warnings"]),
                                "prerequisite_blobs": {n[14:]:oid(leaf.read(n)) for n in leaf.namelist() if n.startswith("prerequisites/")}}
                    row["acceptance"] = {"status": "awaiting_strict_exact_source_receipt",
                                         "previous_distinct_source": baseline}
                    raw_baselines[path] = baseline
            inventory[path] = row
    ancestor = {p["path"]:p["blob"] for p in book["ancestors"]}
    current = args.upstream
    canon = git(args.oma, "ls-tree", "-r", current, "--", *ancestor, OUTER_PATH, f"proofs/{FOUR}.H3.lean", *inventory)
    onmain = {line.split("\t")[1]: line.split("\t")[0].split()[2] for line in canon.decode().splitlines()}
    assert all(onmain.get(p) == v for p,v in ancestor.items())
    base_scenario = dict(ancestor)
    full = dict(ancestor, **{OUTER_PATH: OUTER_BLOB})
    assert select(pub, selected, base_scenario)==[]
    assert select(pub, selected, full)==list(CASE_LABELS.values())
    only_nested = {**full,INNER_PATH:inventory[INNER_PATH]["git_blob"]}
    assert select(pub,selected,only_nested)==list(CASE_LABELS.values())[1:]
    assert select(pub,selected,full,priority={INNER_PATH}) == [CASE_LABELS["ff"], CASE_LABELS["tt"]]
    assert not set(CASE_LABELS.values()) & set(onmain)
    assert pub.CHECKS_PER_RUN == 6
    write_json(out/"plan.json", {"status":"STAGED_PENDING_EXACT_RECEIPTS", "signed_initial_submission":"219be11b07c6596dadcb060a",
                          "upstream_ref":current, "canonical_tree_matches":onmain, "signed_outer_blob":OUTER_BLOB,
                          "central_base":base, "worker_ref":CASE_REF,"publisher_blob":oid(publisher),
                          "effective_prerequisites":"A previously signed reducer enters production dependency resolution only after landing on upstream main. Stage a reducer in the same new manifest if its children are submitted early.",
                          "existing_rows":len(existing), "existing_pairs":len(ready["paired_submissions"]),
                          "row_order":list(CASE_LABELS.values()),"new_pairs":pairs,"inventory":inventory,
                          "ready_with_exact_receipt":eligible, "check_limit":pub.CHECKS_PER_RUN,
                          "tests":{"no_outer_landed":select(pub,selected,base_scenario),
                                   "outer_landed":select(pub,selected,full),
                                   "outer_landed_nested_signed_elsewhere":select(pub,selected,full,priority={INNER_PATH}),
                                   "outer_and_nested_landed":select(pub,selected,only_nested)}})
    print("checked",len(selected),"candidates;",len(eligible),"exact approved receipt;",len(raw_baselines),"distinct original leaf receipts;",len(onmain),"canonical inputs")


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo",type=Path,required=True)
    parser.add_argument("--oma",type=Path,required=True)
    parser.add_argument("--central",required=True)
    parser.add_argument("--upstream",required=True)
    parser.add_argument("--out",type=Path,default=ROOT/"followup")
    verify(parser.parse_args())
