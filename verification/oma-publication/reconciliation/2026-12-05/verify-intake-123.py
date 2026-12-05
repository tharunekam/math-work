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

def verify_signatures(report,archive,directory):
    import base64
    signed={x["earliest_signed"]["seq"]:x for x in report["files"] if x["filing_state"]=="own_signed_receipt_present"}
    seen=set()
    extra=set()
    keys=directory/"allowed-signers"
    key=archive["public_signing_key"]
    key_type,encoded=key.split()
    assert key_type=="ssh-rsa"
    fingerprint="SHA256:"+base64.b64encode(sha256(base64.b64decode(encoded,validate=True)).digest()).decode().rstrip("=")
    assert fingerprint==archive["ssh_key_fingerprint"]=="SHA256:BPZ5tShDqMW9LvLWz0IW851Kb0ov3jOdU8JFh5Et+Mc"
    keys.write_text("tharunekam "+key+"\n")
    dedup=set()
    for batch_id,batch in archive["public_submissions"].items():
        assert batch_id==batch["id"] and batch["handle"]=="tharunekam"
        assert batch["key_type"]==key_type and batch["accepted"]==len(batch["receipts"])
        sign=directory/"signed-manifest.sig"
        sign.write_text(batch["signature"])
        binary=base64.b64decode("".join(l for l in sign.read_text().splitlines() if not l.startswith("-----")),validate=True)
        binary_digest=sha256(binary).hexdigest()
        subprocess.run(["ssh-keygen","-Y","verify","-f",str(keys),"-I","tharunekam","-n","lefttosolve-submit","-s",str(sign)],input=batch["manifest"].encode(),check=True,stdout=subprocess.DEVNULL)
        previous=None
        for r in batch["receipts"]:
            assert r["submission"]==batch_id and r["handle"]=="tharunekam" and r["sigDigest"]==binary_digest
            assert r["seq"] not in dedup
            dedup.add(r["seq"])
            line=" ".join(str(v) for v in ("r1",r["seq"],r["receivedAt"],r["handle"],r["path"],r["gitBlob"],r["sha256"],batch_id,r["sigDigest"],r["prevHash"]))
            assert sha256(line.encode()).hexdigest()==r["entryHash"]
            if previous is not None and r["seq"]==previous["seq"]+1:
                assert r["prevHash"]==previous["entryHash"]
            previous=r
            assert " ".join(["file",r["path"],r["gitBlob"],r["sha256"]]) in batch["manifest"].splitlines()
            if r["seq"] in signed:
                x=signed[r["seq"]]
                assert x["path"]==r["path"] and x["source_blob"]==r["gitBlob"] and x["source_sha256"]==r["sha256"]
                seen.add(r["seq"])
            else:
                extra.add((r["seq"],r["path"],batch_id))
    assert set(signed)==seen and len(seen)==archive["registered_receipts"]==65
    assert len(dedup)==archive["verified_receipts_including_companions"]==67 and len(archive["public_submissions"])==20
    assert extra=={(r["seq"],r["path"],r["batch"]) for r in archive["extra_receipts"]}
    return {"signatures":len(archive["public_submissions"]),"matched_registered_files":len(seen),"other_group_receipts":len(extra),"ssh_key":fingerprint}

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
        signed_archive=json.loads(args.report.with_name("signed-intake-65-at-23134bd9.json").read_bytes())
        signing=verify_signatures(report,signed_archive,root)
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
    print(json.dumps({"canonical":canonical,"publisher":main,"paths":len(registered),"canonical_file_states":dict(counts),"filing_states":dict(filing),"authenticated_signatures":signing},sort_keys=True))

if __name__=="__main__":
    main()
