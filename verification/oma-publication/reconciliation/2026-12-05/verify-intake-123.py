"""Reproduce the immutable publisher, canonical tree and official shorter-proof measurements."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile

def git(repo,*args):
    return subprocess.check_output(["git","-C",str(repo),*args])

def blob_id(repo,revision,path):
    data=git(repo,"ls-tree","-z",revision,"--",path)
    if not data:
        return None
    [entry]=data.rstrip(b"\0").split(b"\0")
    header,name=entry.split(b"\t",1)
    mode,kind,oid=header.split()
    assert name.decode()==path and kind==b"blob",path
    return oid.decode()

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("math_work",type=Path)
    p.add_argument("upstream",type=Path)
    p.add_argument("--report",type=Path,default=Path(__file__).with_name("intake-123-at-23134bd9.json"))
    args=p.parse_args()
    report=json.loads(args.report.read_bytes())
    work,up=args.math_work,args.upstream
    main,canonical=report["publisher_main"],report["canonical"]
    manifest=report["manifest"]
    assert blob_id(work,main,manifest)==report["manifest_blob"]
    assert git(up,"rev-parse",canonical+"^{tree}").decode().strip()==report["canonical_root_tree"]
    registered={x["path"]:x for x in json.loads(git(work,"show",main+":"+manifest))["files"]}
    assert set(registered)=={x["path"] for x in report["files"]} and len(registered)==len(report["files"])==123
    assert blob_id(up,canonical,"tools/prooflen.py")==report["prooflen_blob"]
    counts=Counter()
    filing=Counter()
    with tempfile.TemporaryDirectory() as temp:
        root=Path(temp)
        comparator=root/"prooflen.py"
        comparator.write_bytes(git(up,"show",canonical+":tools/prooflen.py"))
        for row in report["files"]:
            path=row["path"]
            actual=blob_id(up,canonical,path)
            assert actual==row["canonical_blob"],path
            entry=registered[path]
            assert entry["blob"]==row["source_blob"] and entry["sha256"]==row["source_sha256"],path
            assert blob_id(work,main,entry["source"])==entry["blob"],path
            original=git(work,"show",main+":"+entry["source"])
            assert sha256(original).hexdigest()==row["source_sha256"],path
            state="absent" if actual is None else ("identical" if actual==entry["blob"] else "different")
            counts[state]+=1
            filing[row["filing_state"]]+=1
            if actual:
                old=git(up,"show",canonical+":"+path)
                assert sha256(old).hexdigest()==row["canonical_sha256"],path
            if row["missing_prerequisite"]:
                assert blob_id(up,canonical,row["missing_prerequisite"]) is None,path
            for recorded in row["existing_landing_records"]:
                evidence=git(work,"show",main+":"+recorded).decode()
                assert path in evidence and actual in evidence,recorded
            measure=row["replacement_measurement"]
            if measure:
                assert state=="different",path
                (root/"old.lean").write_bytes(old)
                (root/"candidate.lean").write_bytes(original)
                result,n,o=subprocess.check_output([sys.executable,"-I",str(comparator),str(root/"old.lean"),str(root/"candidate.lean")],text=True).split()
                assert (result=="shorter")==measure["shorter_under_current_rules"] and int(n)==measure["candidate_characters"] and int(o)==measure["incumbent_characters"],path
    assert dict(counts)==report["byte_counts"] and dict(filing)==report["filing_counts"]
    print(json.dumps({"canonical":canonical,"publisher":main,"paths":len(registered),"canonical_file_states":dict(counts),"filing_states":dict(filing)},sort_keys=True))

if __name__=="__main__":
    main()
