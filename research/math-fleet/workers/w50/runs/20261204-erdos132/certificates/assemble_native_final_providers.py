"""Verify the two final assembler inputs and reproduce their exact upstream kernel commands."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import subprocess
import tarfile
from zipfile import ZipFile

PACKET=Path("research/math-fleet/workers/w50/runs/20261204-erdos132")
REPO="tharunekam/math-work"
WORKSPACE=Path(os.environ["GITHUB_WORKSPACE"])
TEMP=Path(os.environ["RUNNER_TEMP"])
RECORDS=Path(__file__).with_name("independent-final-provider-inputs.json")
INDEX_SHELL="902f1820efba82baedf412b1d36e4e4b40999552e5ce90b8c9955deeb6c749af"
EARLY_SHELL="6d4dc557f1920a79d5a029f26c10cc410e62aa24fbdee7d48dc7f34cb208e888"
formal=WORKSPACE/"formal"
original=WORKSPACE/"evidence"
inputs=WORKSPACE/"inputs"


def filehash(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()


def check_tar(path):
    streams={}
    manifest=None
    with subprocess.Popen(["zstd","-q","-dc",str(path)],stdout=subprocess.PIPE) as p:
        with tarfile.open(fileobj=p.stdout,mode="r|") as tar:
            for entry in tar:
                if entry.isdir():
                    continue
                key=PurePosixPath(entry.name)
                if not entry.isfile() or key.is_absolute() or ".." in key.parts:
                    raise ValueError("invalid verified member: "+entry.name)
                name=key.as_posix()
                if name in streams or (name=="SHA256SUMS" and manifest is not None):
                    raise ValueError("duplicate verified member: "+name)
                source=tar.extractfile(entry)
                if name=="SHA256SUMS":
                    manifest={}
                    for line in source.read().decode("utf-8").splitlines():
                        digest,filename=line.split(maxsplit=1)
                        filename=PurePosixPath(filename.removeprefix("*")).as_posix()
                        if filename in manifest:
                            raise ValueError("duplicate inventory entry: "+filename)
                        manifest[filename]=digest
                else:
                    hasher=hashlib.sha256()
                    while block:=source.read(1<<20):
                        hasher.update(block)
                    streams[name]=hasher.hexdigest()
        if p.wait():
            raise ValueError("invalid checked zstd stream")
    if manifest != streams:
        raise ValueError("complete object inventory differs in "+path.name)
    return streams


def fetch(record):
    name=record["name"]
    api="repos/"+REPO+"/actions/artifacts/"+str(record["id"])
    live=json.loads(subprocess.check_output(["gh","api",api]))
    if (live["expired"] or live["name"]!=name or live["workflow_run"]["id"]!=record["run"]
            or live["workflow_run"]["head_sha"]!=record["producer"]
            or live["digest"]!="sha256:"+record["sha256"]
            or live["size_in_bytes"]!=record["bytes"]):
        raise ValueError("unaligned producer metadata for "+name)
    archive=TEMP/(name+".zip")
    with archive.open("wb") as f:
        subprocess.run(["gh","api",api+"/zip"],check=True,stdout=f)
    if filehash(archive)!=record["sha256"] or archive.stat().st_size!=record["bytes"]:
        raise ValueError("producer ZIP digest differs: "+name)
    stem=name.removeprefix("w50-") if name.startswith("w50-early") else name
    tarname=stem+".tar.zst"
    with ZipFile(archive) as z:
        names=z.namelist()
        if len(names)!=len(set(names)) or set(names) not in ({tarname},{tarname,tarname+".sha256"}):
            raise ValueError("unexpected producer ZIP layout: "+repr(names))
        for n in names:
            with z.open(n) as r, (inputs/n).open("xb") as f:
                shutil.copyfileobj(r,f)
    archive.unlink()
    tarpath=inputs/tarname
    compressed_digest=filehash(tarpath)
    side=inputs/(tarname+".sha256")
    if side.exists() and side.read_text().split()[0]!=compressed_digest:
        raise ValueError("tar digest differs: "+name)
    objects=check_tar(tarpath)
    print("Accepted producer",name,record["id"],record["sha256"],len(objects),"files",flush=True)
    return dict(record,tar_sha256=compressed_digest,verified_members=len(objects))


def command(group,packet):
    if group=="early":
        script=packet/"certificates/early_six_shards.sh"
        if filehash(script)!=EARLY_SHELL:
            raise ValueError("early assembler bytes differ from pinned producer")
        return ["bash",str(script),"assemble"], formal
    workflow=original/".github/workflows/w50-resume-indexed-six.yml"
    text=workflow.read_text()
    tag="      - name: Check the single ID-indexed impossibility theorem"
    body=text.split(tag,1)[1].split("        run: |\n",1)[1].split("      - uses: actions/upload-artifact",1)[0]
    body="".join(line[10:]+"\n" for line in body.splitlines())
    if hashlib.sha256(body.encode()).hexdigest()!=INDEX_SHELL:
        raise ValueError("indexed assembler bytes differ from pinned producer")
    script=TEMP/"indexed-original.sh"
    script.write_text(body)
    return ["bash",str(script)],WORKSPACE


def run(group):
    row=json.loads(RECORDS.read_bytes())[group]
    actual=subprocess.check_output(["git","-C",str(original),"rev-parse","HEAD"],text=True).strip()
    if actual!=row["source"]:
        raise ValueError("source checkout differs")
    expected=({"w50-early-six-foundation"}|{"w50-early-six-parents-"+str(i) for i in range(8)}
              if group=="early" else {"six-index-deps"}|{"six-index-shard-"+str(i) for i in range(8)})
    if {r["name"] for r in row["inputs"]}!=expected or len(row["inputs"])!=9:
        raise ValueError("incomplete standard provider inputs")
    inputs.mkdir()
    with ThreadPoolExecutor(max_workers=2) as pool:
        attest=list(pool.map(fetch,row["inputs"]))
    packet=original/PACKET
    cmd,cwd=command(group,packet)
    version=subprocess.check_output(["lean","--version"],cwd=formal,text=True).strip()
    if "4.33.1" not in version or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
        raise ValueError("wrong native kernel")
    env=os.environ.copy()
    pieces=subprocess.check_output(["lake","env","printenv","LEAN_PATH"],cwd=formal,text=True).strip().split(os.pathsep)
    env["LEAN_PATH"]=os.pathsep.join(str((formal/p).resolve()) for p in pieces if p)
    env["ELAN_TOOLCHAIN"]="leanprover/lean4:v4.33.1"
    print("Native kernel",version,"source",actual,"command",cmd,flush=True)
    subprocess.run(cmd,cwd=cwd,env=env,check=True)
    tarpath=WORKSPACE/("early-six.tar.zst" if group=="early" else "six-index-final.tar.zst")
    files=check_tar(tarpath)
    root,symbol,work=(("EarlyGeometryApplied","Erdos132.Coverage.EarlyGeometry.six_site_root",TEMP/"early-six-work")
                      if group=="early" else ("AllSixRootObstructions","Erdos132.Coverage.SixForbidden.all_impossible",formal))
    if root+".olean" not in files or root+".lean" not in files:
        raise ValueError("final root absent")
    tests=WORKSPACE/"separate-import"
    tests.mkdir()
    probe=tests/"SeparateProviderImport.lean"
    probe.write_text("import "+root+"\n#check "+symbol+"\n#print axioms "+symbol+"\n",encoding="utf-8")
    env["LEAN_PATH"]=os.pathsep.join([str(work),env["LEAN_PATH"]])
    verify=["lean","-j1","-o","SeparateProviderImport.olean",probe.name]
    result=subprocess.run(verify,cwd=tests,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    raw=result.stdout
    logfile=tests/"SeparateProviderImport.log"
    logfile.write_bytes(raw)
    print(raw.decode(),end="",flush=True)
    result.check_returncode()
    subprocess.run(["python",str(packet/"checks/audit_lean_log.py"),str(probe),str(logfile)],check=True)
    if ("'"+symbol+"' depends on axioms:") not in raw.decode():
        raise ValueError("ordinary consumer did not print the root axiom report")
    (tests/"provider-verdict.json").write_text(json.dumps(dict(provider=row["output"],kernel=version,
        checker_commit=os.environ["GITHUB_SHA"],source_commit=actual,inputs=attest,final_tar_sha256=filehash(tarpath),
        final_module=root,final_source_sha256=files[root+".lean"],final_object_sha256=files[root+".olean"],
        complete_export_members=len(files),separate_module_import=verify,axioms_stdout=raw.decode(),exit=0),indent=2)+"\n")
    print("Verified complete provider",row["output"],"using nine pinned producers; fresh native import exit status 0",flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("group",choices=["early","indexed"])
    run(parser.parse_args().group)
