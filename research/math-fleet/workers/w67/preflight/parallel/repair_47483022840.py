"""Recover only the unresolved partition of run 47483022840; never claim a target.

The original scan rejects a batch if a filing-directory entry is a Git blob,
symlink or gitlink, discarding unrelated valid trees in that batch. Such an
entry has no children in that repository's Git tree; do not follow symlinks
or submodule links. Preserve its mode and object ID as evidence of absence.
All other directory/object/hash errors remain fail-closed.
"""
import argparse
import hashlib
import importlib.util
import json
import re
import subprocess
from pathlib import Path
import shutil
import sys
import tempfile
from types import SimpleNamespace

HERE=Path(__file__).resolve().parent
MANIFEST="4d1f70872d5921d6fb4283aa86b3229d16057e139fcd852ad6212de7c2fb7218"
SCOPE="13f30515cff44e09d5244b97379e62c2e6635dca281d0be1995e410964f0e6eb"
SHARD="3a6acd172cc1ca5ce1bf2a6f7f1667c9cb574286691bb6165dfa3af2a91ec6b2"
# Git stores modes as octal text; older/noncanonical trees may use zero
# padding or regular-file permission bits other than 0644/0755. A raw
# mode string is not itself a type test. Keep the exact bytes in evidence.
def mode_kind(raw):
    if not isinstance(raw,bytes) or not re.fullmatch(rb"[0-7]{5,8}",raw):
        return None
    mode=int(raw,8)
    if mode>0o177777:
        return None
    kind=mode & 0o170000
    return {0o40000:"tree",0o100000:"non_tree",0o120000:"non_tree",
            0o160000:"non_tree"}.get(kind)


def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def scan_repaired(c,mod,work,shas,scope):
    class VerifiedReader(mod.Reader):
        def get(self,sha,kind):
            raw=super().get(sha,kind)
            if hashlib.sha1(kind+b" "+str(len(raw)).encode()+b"\0"+raw).hexdigest()!=sha:
                raise ValueError("Git object ID mismatch")
            return raw

    mod.fetch(work,shas,"tree:0")
    with VerifiedReader(work) as reader:
        roots={sha:mod.commit_root(reader,sha) for sha in shas}
    mod.fetch(work,sorted(set(roots.values())),"tree:0")
    dirs={};blocked={};noncanonical={};bad={}
    with VerifiedReader(work) as reader:
        for root in sorted(set(roots.values())):
            entries=mod.tree_entries(reader,root,{d.encode() for d in c.DIRECTORIES})
            dirs[root]={d:None for d in c.DIRECTORIES};blocked[root]={};noncanonical[root]={}
            for name,(mode,oid) in entries.items():
                d=name.decode()
                if not c.valid_oid(oid):
                    raise ValueError("Invalid filing parent object ID")
                kind=mode_kind(mode)
                if kind=="tree":
                    dirs[root][d]=oid
                    if mode!=b"40000":
                        noncanonical[root][d]={"mode":mode.decode(),"object":oid}
                elif kind=="non_tree":
                    blocked[root][d]={"mode":mode.decode(),"object":oid}
                else:
                    # Isolate the exact root rather than losing all other
                    # 383 immutable heads. Do not infer absence from unknown
                    # modes, and retain the bytes needed for a further repair.
                    bad[root]=f"Unexpected filing parent mode at root {root}, path {d}, raw hex {mode.hex()}, object {oid}"
    trees={(d,oid) for root,by_dir in dirs.items() if root not in bad
           for d,oid in by_dir.items() if oid}
    hits={}
    if trees:
        oids=sorted({oid for _,oid in trees})
        for i in range(0,len(oids),384):
            mod.fetch(work,oids[i:i+384],"tree:0")
        with VerifiedReader(work) as reader:
            for d,oid in sorted(trees):
                hits[d,oid]=scope.matches(d,reader.get(oid,b"tree"))
    result={}
    for sha,root in roots.items():
        if root in bad:
            result[sha]={"method":"unresolved","reason":bad[root]}
            continue
        ev={"method":"git_tree","root":root,"directories":dirs[root],
            "hits":{p:v for d,oid in dirs[root].items() for p,v in hits.get((d,oid),{}).items()}}
        if blocked[root]:
            ev["non_tree_parents"]=blocked[root]
        if noncanonical[root]:
            ev["noncanonical_tree_parents"]=noncanonical[root]
        result[sha]=ev
    return result


def install(c):
    original=c.scan_git;validate=c.validate
    def scan(mod,work,shas,scope):
        try:
            return original(mod,work,shas,scope)
        except ValueError as exc:
            if str(exc)!="Filing directory is not a Git tree":
                raise
            return scan_repaired(c,mod,work,shas,scope)
    def checked(pin,ev,scope):
        validate(pin,ev,scope)
        if "non_tree_parents" in ev:
            parents=ev["non_tree_parents"]
            if ev["method"]!="git_tree" or not isinstance(parents,dict) or not parents:
                raise ValueError("Non-tree evidence must be a nonempty Git-tree parent map")
            for d,entry in parents.items():
                if (d not in c.DIRECTORIES or ev["directories"][d] is not None
                        or not isinstance(entry,dict) or set(entry)!={"mode","object"}
                        or not isinstance(entry["mode"],str)
                        or mode_kind(entry["mode"].encode())!="non_tree"
                        or not c.valid_oid(entry["object"])
                        or any(p.startswith(d+"/") for p in ev["hits"])):
                    raise ValueError("Inconsistent non-tree filing parent")
        if "noncanonical_tree_parents" in ev:
            parents=ev["noncanonical_tree_parents"]
            if ev["method"]!="git_tree" or not isinstance(parents,dict) or not parents:
                raise ValueError("Noncanonical tree evidence must be a nonempty Git-tree parent map")
            for d,entry in parents.items():
                if (d not in c.DIRECTORIES or not isinstance(entry,dict) or set(entry)!={"mode","object"}
                        or not isinstance(entry["mode"],str) or entry["mode"]=="40000"
                        or mode_kind(entry["mode"].encode())!="tree"
                        or not c.valid_oid(entry["object"]) or ev["directories"][d]!=entry["object"]):
                    raise ValueError("Inconsistent noncanonical tree filing parent")
    c.scan_git=scan;c.validate=checked


def regression(c):
    fixture=load("w67_non_tree_fixture",HERE/"check_dynamic_paths.py")
    with tempfile.TemporaryDirectory() as tmp:
        root=Path(tmp);repo=root/"source";repo.mkdir()
        fixture.git(repo,"init","-q")
        fixture.git(repo,"config","user.name","fixture")
        fixture.git(repo,"config","user.email","fixture@example.invalid")
        fixture.git(repo,"config","uploadpack.allowFilter","true")
        fixture.git(repo,"config","uploadpack.allowAnySHA1InWant","true")
        fixture.write(repo,"proofs/unrelated.lean","unrelated")
        fixture.write(repo,"statements/"+fixture.A+".lean","exact statement")
        fixture.write(repo,fixture.R42,"exact reduction")
        normal=fixture.commit(repo,"normal")
        shutil.rmtree(repo/"proofs")
        (repo/"proofs").symlink_to("statements",target_is_directory=True)
        symlink=fixture.commit(repo,"proofs is a symlink, not a tree")
        (repo/"proofs").unlink()
        fixture.write(repo,"proofs","regular blob")
        blob=fixture.commit(repo,"proofs is a blob, not a tree")
        def raw_mode_commit(base,old,new):
            raw=subprocess.check_output(["git","-C",str(repo),"cat-file","tree",base+"^{tree}"])
            assert raw.count(old)==1
            oid=subprocess.check_output(["git","-C",str(repo),"hash-object","--literally","-w","-t","tree","--stdin"],
                                        input=raw.replace(old,new)).decode().strip()
            return fixture.git(repo,"commit-tree",oid,"-m","raw-mode regression")
        padded=raw_mode_commit(normal,b"40000 proofs"+bytes([0]),b"040000 proofs"+bytes([0]))
        legacy_blob=raw_mode_commit(blob,b"100644 proofs"+bytes([0]),b"100664 proofs"+bytes([0]))
        assert mode_kind(b"040000")=="tree" and mode_kind(b"100664")=="non_tree"
        assert mode_kind(b"060000") is None and mode_kind(b"invalid") is None
        scope=fixture.new_scope(root,normal)
        helper=c.load_helper(fixture.HELPER)
        work=root/"bare";work.mkdir()
        helper.git(["init","--bare","-q"],cwd=work)
        helper.git(["remote","add","origin",repo.as_uri()],cwd=work)
        ordinary=c.scan_git(helper,work,[normal],scope)[normal]
        try:
            c.scan_git(helper,work,[normal,symlink,blob],scope)
        except ValueError as exc:
            assert str(exc)=="Filing directory is not a Git tree"
        else:
            raise AssertionError("Original scanner did not reproduce the observed failure")
        install(c)
        got=c.scan_git(helper,work,[normal,symlink,blob,padded,legacy_blob],scope)
        assert got[normal]==ordinary
        for sha,mode in [(symlink,"120000"),(blob,"100644"),(legacy_blob,"100664")]:
            ev=got[sha]
            assert ev["directories"]["proofs"] is None
            assert ev["non_tree_parents"]["proofs"]=={
                "mode":mode,"object":fixture.git(repo,"rev-parse",sha+":proofs")}
            assert scope.key(fixture.A) not in ev["hits"]
            assert fixture.R42 in ev["hits"] and "statements/"+fixture.A+".lean" in ev["hits"]
            pin={"number":1,"sha":sha,"base":None}
            c.validate(pin,ev,scope)
            bad={**ev,"non_tree_parents":{"proofs":{"mode":"40000","object":"1"*40}}}
            try:
                c.validate(pin,bad,scope)
            except ValueError:
                pass
            else:
                raise AssertionError("Inconsistent parent accepted")
        ev=got[padded]
        assert ev["directories"]==ordinary["directories"] and ev["hits"]==ordinary["hits"]
        assert ev["noncanonical_tree_parents"]=={"proofs":{"mode":"040000","object":ordinary["directories"]["proofs"]}}
        c.validate({"number":1,"sha":padded,"base":None},ev,scope)
        assert "non_tree_parents" not in ev
        print(json.dumps({"noncanonical_mode_regression":"passed","regression":"passed","ordinary_evidence_unchanged":True,
                          "blob_and_symlink_parent_absence_verified":True,
                          "other_directory_hits_retained":True,"bad_parent_evidence_rejected":True}))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--test",action="store_true")
    p.add_argument("--membership",type=Path)
    p.add_argument("--receipts",type=Path)
    p.add_argument("--out",type=Path)
    a=p.parse_args()
    c=load("w67_recovery_census",HERE/"census.py")
    if a.test:
        regression(c)
        return 0
    if not all((a.membership,a.receipts,a.out)):
        p.error("Provide membership, original shard receipts, and new output directory")
    install(c)
    recovery=load("w67_original_recovery",HERE/"recover_shard.py")
    scope=c.Cohort(HERE/"cohort.json",SCOPE)
    request=c.source_request(HERE/"shard-request.json")
    manifest,checksum=c.pin_manifest(a.membership,request,MANIFEST)
    if len(manifest)!=142896 or request!={"run":47479909902,"attempt":1}:
        raise ValueError("Unexpected original membership")
    sources={i:a.receipts/f"w67-pins-47483022840-1-{i}"/f"shard-{i}.jsonl" for i in range(10)}
    if not all(v.is_file() for v in sources.values()):
        raise ValueError("Missing original shard receipt")
    a.out.mkdir(parents=True,exist_ok=False)
    args=SimpleNamespace(scope=scope,helper=HERE.parent/"pr_paths.py",
        request_meta=request,sha256=checksum,shards=10,index=2,minutes=60,chunk=384,
        prior=sources[2],prior_sha256=SHARD,out=a.out/"recovered")
    report=recovery.recover(c,args,manifest)
    if report["original_pairs"]!=14292 or report["reused_verified_pairs"]!=13908 or report["submitted_to_checker"]!=384:
        raise ValueError("Recovered partition differs from independently verified original artifact")
    combined=a.out/"combined-shards";combined.mkdir()
    for i,source in sources.items():
        shutil.copyfile(args.out/"shard-2.jsonl" if i==2 else source,combined/f"shard-{i}.jsonl")
    args.receipts=combined;args.out=a.out/"aggregate"
    status=c.aggregate(args,manifest)
    print(json.dumps({"recovery":{k:report[k] for k in
        ("reused_verified_pairs","submitted_to_checker","new_verified_pairs","filing_rows_complete")},
        "aggregate_exit":status}))
    return 0 if report["filing_rows_complete"] and status==0 else 2


if __name__=="__main__":
    sys.exit(main())
