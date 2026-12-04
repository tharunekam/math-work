"""Recover the small exact receipt from the completed large m5 artifact."""
import hashlib,json,os,subprocess,zipfile
from pathlib import Path
REPO="tharunekam/math-work"
ARTIFACT=15880920977
RUN=47406635812
SOURCE="8840d1320393522fae28550352aacaf386d118ee"
ZIP_SHA="fb4acff7650b7f47599e8575295fffcbfa9cf7ab5785554df12ab88c0c8a0a5d"
ZIP_BYTES=971644487
CNF_SHA="0939cf47cb329f8be4e8b7bcb727538097c1a54433d9c2ad701b813af374c4b5"

def main():
    out=Path("receipt")
    out.mkdir()
    meta=json.loads(subprocess.check_output(["gh","api",f"repos/{REPO}/actions/artifacts/{ARTIFACT}"],timeout=60))
    assert meta["id"]==ARTIFACT and not meta["expired"]
    assert meta["size_in_bytes"]==ZIP_BYTES and meta["digest"]=="sha256:"+ZIP_SHA
    assert meta["workflow_run"]["id"]==RUN and meta["workflow_run"]["head_sha"]==SOURCE
    (out/"original-artifact.json").write_text(json.dumps(meta,indent=2)+"\n")
    target=Path("source-artifact.zip")
    with target.open("wb") as dst:
        subprocess.run(["gh","api",f"repos/{REPO}/actions/artifacts/{ARTIFACT}/zip"],stdout=dst,check=True,timeout=600)
    assert target.stat().st_size==ZIP_BYTES
    with target.open("rb") as src:
        assert hashlib.file_digest(src,"sha256").hexdigest()==ZIP_SHA
    records={}
    with zipfile.ZipFile(target) as z:
        for info in z.infolist():
            if info.is_dir():
                continue
            assert not Path(info.filename).is_absolute() and ".." not in Path(info.filename).parts
            with z.open(info) as member:
                checksum=hashlib.file_digest(member,"sha256").hexdigest()
            records[info.filename]={"bytes":info.file_size,"sha256":checksum}
            if info.file_size<300000 and Path(info.filename).suffix in {".json",".log",".txt"}:
                dest=out/"raw"/info.filename
                dest.parent.mkdir(parents=True,exist_ok=True)
                dest.write_bytes(z.read(info))
        result=json.loads(z.read("m5/result.json"))
        assert result["runner_commit"]==SOURCE and result["status"]=="CHECKED_LOWER_TABLE_UNSAT"
        assert result["solver_exit"]==20 and result["cnf_sha256"]==CNF_SHA
        assert result["checker"]["empty"] is True and result["checker"]["derived"]>0
        assert records["m5/m5-lower.cnf"]["sha256"]==CNF_SHA
        assert records["m5/m5-lower.raw.lrat.gz"]["sha256"]==result["native_trace_sha256"]
        assert records["m5/m5-lower.trim.lrat.xz"]["sha256"]==result["trimmed_xz_sha256"]
        assert json.loads(z.read("m5/replay.log"))==result["checker"]
    receipt={"kind":"minimum_five_lower_table_checked_unsat","target":"oeis-a214294",
       "workflow_run":f"https://github.com/{REPO}/actions/runs/{RUN}","source_commit":SOURCE,
       "original_artifact_id":ARTIFACT,"original_zip_sha256":ZIP_SHA,"original_zip_bytes":ZIP_BYTES,
       "extraction_commit":os.environ["GITHUB_SHA"],"original_members":records,"result":result,
       "full_root_solved":False,"official_checker_accepted":False,"kernel_checked":False,
       "scope":"299 lower interfaces after horizontal-reflection reduction; complete cap-table provenance and the whole-board kernel proof are separate obligations."}
    (out/"CHECKER-RECEIPT.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps(receipt),flush=True)
if __name__=="__main__":
    main()
