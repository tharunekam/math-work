"""Validate the staged archive using the exact central publisher against a private Git commit."""
import argparse
import json
import os
from pathlib import Path
import tempfile

from followup import CASE_LABELS, INNER_PATH, OUTER_BLOB, OUTER_PATH, PUBLISH, git, module, write_json
import subprocess


def staging_tree(repo, base, overlay, scratch):
    env = dict(os.environ, GIT_INDEX_FILE=str(scratch/"index"),
               GIT_AUTHOR_NAME="Local archive replay", GIT_AUTHOR_EMAIL="local@example.invalid",
               GIT_COMMITTER_NAME="Local archive replay",GIT_COMMITTER_EMAIL="local@example.invalid")
    def run(*args, data=None):
        return subprocess.check_output(["git","-C",str(repo),*args],input=data,env=env).decode().strip()
    run("read-tree",base)
    paths = {}
    for item in sorted(overlay.rglob("*")):
        if item.is_file():
            path=item.relative_to(overlay).as_posix()
            blob=run("hash-object","-w","--stdin",data=item.read_bytes())
            run("update-index","--add","--cacheinfo",f"100644,{blob},{path}")
            paths[path]=blob
    tree = run("write-tree","--missing-ok")
    commit = run("commit-tree",tree,"-p",base,"-m","Local archive-stage validation")
    changes = run("diff-tree","--no-commit-id","--name-only","-r",base,commit).splitlines()
    assert set(paths)==set(changes)
    return commit, paths


def main(args):
    stage=args.stage
    intake=json.loads((stage/"intake.json").read_text())
    plan=json.loads(args.plan.read_bytes())
    base=intake["central_parent"]
    initial=json.loads(git(args.math,"show",f"{base}:{PUBLISH}/ready.json"))
    final=json.loads((stage/"overlay"/PUBLISH/"ready.json").read_bytes())
    assert final==dict(initial,files=initial["files"]+intake["rows"],paired_submissions=initial["paired_submissions"]+intake["paired_submissions"])
    paths=[r["path"] for r in intake["rows"]]
    expected=set(paths)
    with tempfile.TemporaryDirectory() as tmp:
        scratch=Path(tmp)
        code=scratch/"oma_publish.py"
        code.write_bytes(git(args.math,"show",f"{base}:tools/oma_publish.py"))
        pub=module(code)
        shadow,changes=staging_tree(args.math,base,stage/"overlay",scratch)
        assert len(changes)==2*len(paths)+1
        # Archive every new row through the unmodified production verifier; existing rows already passed
        # through the merge of the recorded central base and are compared in full above.
        rows=[]
        for entry in intake["rows"]:
            path=entry["path"]
            candidate=pub.archive_candidate(args.math,shadow,PUBLISH,path,entry["source"],entry["sha256"],entry["receipt"],entry["receipt_sha256"])
            assert candidate["source"]==(stage/"overlay"/entry["source"]).read_bytes()
            assert candidate["digest"]==entry["sha256"] and candidate["prerequisite_path"]==plan["inventory"][path]["prerequisite"]
            for group in final["paired_submissions"]:
                if path in group:candidate["paired_paths"]=group
            rows.append(candidate)
        canonical=plan["canonical_tree_matches"]
        no_parent=[r["path"] for r in pub.check_inputs(rows,canonical)]
        parent_landed=[r["path"] for r in pub.check_inputs(rows,dict(canonical,**{OUTER_PATH:OUTER_BLOB}))]
        assert no_parent==[] and parent_landed==paths
        paired=intake["paired_submissions"]
        if paired:
            n,leaf=paired[0]
            for absent in (n,leaf):
                other_member=leaf if absent==n else n
                selection=pub.check_inputs([r for r in rows if r["path"]!=absent],dict(canonical,**{OUTER_PATH:OUTER_BLOB}))
                assert other_member not in {r["path"] for r in selection}
        write_json(stage/"production-validation.json",{"central":base,"private_archive_commit":shadow,
                   "production_publisher_blob":git(args.math,"rev-parse",f"{base}:tools/oma_publish.py").decode().strip(),
                   "prior_files_intact":len(initial["files"]),"prior_pairs_intact":len(initial["paired_submissions"]),
                   "new_paths":paths,"ordered_pair":paired,"changes":changes,
                   "selected_absent_signed_outer":no_parent,"selected_with_landed_outer":parent_landed,
                   "both_incomplete_pair_orders_deferred":bool(paired)})
    print("archive rows verified",len(paths),"changes",len(changes),"waiting for outer",len(paths)-len(no_parent))

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for flag in ("stage","plan","math"):parser.add_argument("--"+flag,type=Path,required=True)
    main(parser.parse_args())
