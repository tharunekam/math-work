"""Verify seven ordinal/rank pairs against the full source-extracted raw arrays."""
from pathlib import Path
from hashlib import sha256
from datetime import datetime, timezone
import tempfile, json, os, subprocess, sys

here=Path(__file__).resolve().parent
release,base=map(lambda arg: Path(arg).resolve(),sys.argv[1:3])
lean=release/"bin/lean"
src=here/"RuntimeRowIndices.lean"
lib=Path(os.getenv("LEAN_SHARED_DIR",release/"lib/lean"))
env={**os.environ,"PATH":str(release/"bin")+os.pathsep+os.environ["PATH"],
    "LEAN_PATH":str(base)+(os.pathsep+os.environ["E107_INIT_CACHE"] if os.getenv("E107_INIT_CACHE") else ""),
    "MIMALLOC_EAGER_COMMIT":"0","MIMALLOC_PURGE_DELAY":"0","MALLOC_ARENA_MAX":"1","LEAN_NUM_THREADS":"1"}
def digest(p):return sha256(p.read_bytes()).hexdigest()
version=subprocess.check_output([lean,"--version"],text=True,env=env).strip()
assert "4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
binding=json.loads((base/"extraction.json").read_text())
assert binding["source_sha256"]=="53e0f187ea17db7a6b65ea38e2ed19b54c9a15e13215ab4a6908ee603530a703"
assert digest(base/"E107FixedLeaves.lean")==binding["executable_excerpt_sha256"]
result={"utc":datetime.now(timezone.utc).isoformat(),"type":"Compiled native evaluation of seven raw and selected row lookups",
    "lean":version,"candidate_sha256":binding["source_sha256"],"files_sha256":{p.name:digest(p) for p in
    (src,here/"runtime-replay.py",base/"E107FixedLeaves.lean",base/"E107FixedLeaves.olean",base/"E107FixedLeaves.o")}}
with tempfile.TemporaryDirectory() as td:
    cfile=Path(td)/"row-index.c"; exe=Path(td)/"row-index"
    commands=[[lean,"-j1","-M600","-DElab.async=false","-DwarningAsError=true","-c",cfile,src.name],
              [os.getenv("CC","gcc"),"-O1","-DNDEBUG","-I"+str(release/"include"),cfile,base/"E107FixedLeaves.o",
               "-L"+str(lib),"-Wl,-rpath,"+str(lib),"-lleanshared","-o",exe],[exe]]
    logs=[]; result["step_exits"]={}
    for name,cmd in zip(("lean_to_c","native_link","full_raw_and_selected_lookup"),commands):
        p=subprocess.run(cmd,env=env,capture_output=True,cwd=here)
        logs.extend((p.stdout,p.stderr)); result["step_exits"][name]=p.returncode
        if p.returncode:
            sys.stderr.buffer.write(p.stdout+p.stderr);sys.exit(1)
    (here/"runtime.log").write_bytes(b"".join(logs))
    result["lookup_output"]=(here/"runtime.log").read_text().splitlines()
    assert len(result["lookup_output"])==7
    result["runtime_log_sha256"]=digest(here/"runtime.log")
(here/"runtime-receipt.json").write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps(result["step_exits"]))
