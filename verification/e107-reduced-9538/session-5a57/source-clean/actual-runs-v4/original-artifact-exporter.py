"""Download and authenticate an original SOURCE_CLEAN artifact with the separately reviewed frozen reader.
No Lean execution, archived-code execution, gate modification, or ref mutation is performed.
The JSON payload must identify its immutable activation, exact raw metadata, pinned controls,
reader and binding bytes, and original GitHub artifact download reference.
"""
import json, sys
from pathlib import Path
payload = json.loads(Path(sys.argv[1]).read_text())

import ast, hashlib, importlib.util, json, os, pathlib, shutil, subprocess, sys, tempfile, time, urllib.request
def fp(data):
    return {"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()}
base=pathlib.Path("/workspace/scratch/4a9587a81800")
base.mkdir(parents=True,exist_ok=True)
with tempfile.TemporaryDirectory(dir=base,prefix="e107_original_auth_") as tmp:
    t=pathlib.Path(tmp)
    for name,entry in payload["inputs"].items():
        raw=entry["content"].encode()
        if "pin" in entry: assert fp(raw)==entry["pin"],"Input fingerprint differs: "+name
        (t/name).write_bytes(raw)
    assert payload["activation_commit"] == json.loads(payload["inputs"]["binding.json"]["content"])["head_sha"] == json.loads(payload["inputs"]["run.json"]["content"])["head_sha"], "Export activation differs from actual binding/run"
    metadata=json.loads(payload["inputs"]["artifact.json"]["content"])
    size=metadata["size_in_bytes"]
    assert 0<size<=8*1024**3 and shutil.disk_usage(t).free>size+64*1024**2
    zpath=t/"original.zip"
    begin=time.monotonic()
    with urllib.request.urlopen(payload["download_url"],timeout=60) as response,zpath.open("wb") as out:
        received=0
        while True:
            chunk=response.read(1048576)
            if not chunk:break
            received+=len(chunk)
            assert received<=size,"Original download exceeds API size"
            out.write(chunk)
    assert received==size,"Original ZIP size differs"
    h=hashlib.sha256()
    with zpath.open("rb") as stream:
        for chunk in iter(lambda:stream.read(1048576),b""):h.update(chunk)
    assert metadata["digest"]=="sha256:"+h.hexdigest(),"Original ZIP API digest differs"
    argv=[sys.executable,"-I",str(t/"reader.py"),"--zip",str(zpath),
          "--run",str(t/"run.json"),"--jobs",str(t/"jobs.json"),"--artifact",str(t/"artifact.json"),
          "--binding",str(t/"binding.json"),"--binding-sha256",payload["binding_sha256"],
          "--request",str(t/"request.json"),"--driver",str(t/"driver.py"),"--workflow",str(t/"workflow.yml"),
          "--report",str(t/"authentication.json")]
    with (t/"reader.stdout").open("wb") as out,(t/"reader.stderr").open("wb") as err:
        run=subprocess.run(argv,stdout=out,stderr=err,timeout=1800)
    report_raw=(t/"authentication.json").read_bytes()
    report=json.loads(report_raw)
    reader_stdout=(t/"reader.stdout").read_bytes()
    reader_stderr=(t/"reader.stderr").read_bytes()
    spec=importlib.util.spec_from_file_location("original_reader_for_archive_export",t/"reader.py")
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    archive=module.Archive(zpath,metadata)
    try:
        native_receipt=archive.read("receipt.json")
        raw_files={}
        for name in archive.files:
            if name.startswith("raw/") or name in ("SHA256SUMS","receipt.json") or name.startswith(("runtime/","provenance/","setup/")):
                raw=archive.read(name,8*1024**2)
                raw_files[name]={"identity":archive.hashes[name],"text":raw.decode()}
        source_hashes={name:value for name,value in archive.hashes.items() if name.startswith("native/build/") and name.endswith(".lean")}
        exported={"schema":"e107-local-original-artifact-authentication-export/v1",
                  "session":"sess-20261214-0558-5a57","quadrant":payload["quadrant"],
                  "controls_freeze":payload["controls_freeze"],"activation_commit":payload["activation_commit"],
                  "metadata_provenance":payload["metadata_provenance"],
                  "input_identities":{n:fp(x["content"].encode()) for n,x in payload["inputs"].items()},
                  "original_metadata":{n:payload["inputs"][n]["content"] for n in ("run.json","jobs.json","artifact.json","artifact-collection.json")},
                  "original_archive":archive.identity,
                  "reader_execution":{"argv":argv,"exit_code":run.returncode,"elapsed_seconds":round(time.monotonic()-begin,3),
                                      "python":sys.version,"stdout":reader_stdout.decode(),"stderr":reader_stderr.decode()},
                  "reader_report":{"identity":fp(report_raw),"raw":report_raw.decode()},
                  "native_receipt":{"identity":fp(native_receipt),"raw":native_receipt.decode()},
                  "original_text_files":raw_files,"original_source_hashes":source_hashes,
                  "accepted_native_quadrant":run.returncode==0 and report["accepted_native_quadrant"] is True,
                  "official_stock_accepted":False,"root_problem_proved":False,"publication_performed":False,
                  "lean_executed_by_local_authentication":False}
        print(json.dumps(exported,separators=(",",":")))
    finally:
        archive.z.close()
