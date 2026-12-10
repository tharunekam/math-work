"""Check the GitHub job log against the exact original artifact, including compressed fallback copies."""
import base64, hashlib, json, re, zipfile, zlib
from pathlib import Path

def require(ok, why):
    if not ok:
        raise ValueError(why)

def check():
    run=json.loads(Path("run.json").read_bytes())
    job=json.loads(Path("job.json").read_bytes())
    meta=json.loads(Path("artifact-metadata.json").read_bytes())
    archive=Path("original.zip").read_bytes()
    log=Path("job.log").read_text()
    require(run["id"]==job["run_id"]==48467845531 and job["id"]==148884310280, "run and job")
    require(run["conclusion"]==job["conclusion"]=="success" and all(s["conclusion"]=="success" for s in job["steps"]), "job status")
    require(meta["name"]=="e107-mask-a639-48467845531-1", "artifact name")
    digest=hashlib.sha256(archive).hexdigest()
    require(len(archive)==meta["size_in_bytes"] and "sha256:"+digest==meta["digest"], "artifact identity")
    require(digest in log and "Artifact ID "+str(meta["id"]) in log, "artifact log identity")
    pattern=r'(?m)^\S+ E107_MASK_(BEGIN|DATA|END|RECEIPT) (.+)$'
    started={}
    got={}
    receipt=None
    with zipfile.ZipFile("original.zip") as z:
        for op, line in re.findall(pattern,log):
            if op=="RECEIPT":
                require(receipt is None,"duplicate receipt")
                receipt=json.loads(line)
                require(receipt==json.loads(z.read("receipt.json")),"log receipt")
                continue
            name,*fields=line.split()
            if op=="BEGIN":
                require(name not in started and name not in got, "duplicate record")
                size,sha,encoded=fields
                started[name]=[int(size),sha,int(encoded),""]
            elif op=="DATA":
                offset,piece=fields
                require(int(offset)==len(started[name][-1]),"record offset")
                started[name][-1]+=piece
            else:
                size,sha,encoded,raw=started.pop(name)
                require(len(raw)==encoded, "encoded size")
                b=zlib.decompress(base64.b64decode(raw, validate=True))
                require(len(b)==size and hashlib.sha256(b).hexdigest()==sha and b==z.read(name), "log copy "+name)
                got[name]=sha
    require(receipt and not started and set(got)=={"lean-version.txt","toolchain-archive-check.log","receipt.json","request.json"},"log coverage")
    print(json.dumps(dict(archive_sha256=digest,log_sha256=hashlib.sha256(Path("job.log").read_bytes()).hexdigest(),
                          artifact_id=meta["id"],compressed_copies=got,receipt_matches=True),indent=2))
if __name__=="__main__":
    check()
