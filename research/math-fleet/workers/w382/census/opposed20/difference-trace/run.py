"""Replay the pinned original frontier join once, and verify its complete stable trace."""
import argparse
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

here = Path(__file__).resolve().parent
original = here.parent / "joint"
population = here.parents[1] / "population21"
producer = "b2257c26483678942f9c3c9153c3fdbaa5bb3683"
source_blobs = {"join.cpp":"b20cf4a86e85b6f3276d37eb9bc91666f342745b","frontier_search.hpp":"b016b257640a5e2d17439c6c1e1717a2e72e60e0","census.hpp":"05a5aabbfd42dbf33e618a1f03fdd4954f0a97f2","run_join.py":"f82626f33b4325b8c20d8eda7b990e5c9d603f92"}
expected_counts = [0,4194304,111180498,43664460,13147146896,2454508604,6827387261,2892294,0,18315422863504416149]
expected_histogram = [144193,133276,198232,290978,169217,218167,226690,274417,353059,288930,150162,61152,55733,56896,38550,61183,43133,19340,54837,31166,13537,5801,2174,1325,118,20,7,1,0]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("output",type=Path)
args = parser.parse_args()
dest = args.output.resolve()
dest.mkdir(parents=True,exist_ok=True)
(dest/"receipt.json").unlink(missing_ok=True)

def digest(path):
    with path.open("rb") as stream:
        return sha256(stream.read()).hexdigest()

def blob(data):
    return sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()

manifest = population / "manifest.json"
assert digest(manifest) == "e78710d46a44fd1cd29495a95c39419d9f8f09fe63b6fd8927ce9be0091c9901"
catalogue = json.loads(manifest.read_bytes())
assert catalogue["masks"] == 8281508 and len(catalogue["chunks"]) == 8
inputs = []
for part in catalogue["chunks"]:
    file = population / part["name"]
    assert file.stat().st_size == part["bytes"] and digest(file) == part["sha256"], file
    inputs.extend([str(file),str(part["prior"])])
for name,expected in source_blobs.items():
    assert blob((original/name).read_bytes()) == expected, name

def insert_once(text, old, new):
    assert text.count(old) == 1, old
    return text.replace(old,new)

records = []
def execute(argv, work, name, timeout):
    before = time.monotonic()
    with (dest/(name+".stdout")).open("wb") as out, (dest/(name+".stderr")).open("wb") as err:
        process = subprocess.run(argv,cwd=work,stdout=out,stderr=err,timeout=timeout)
    entry = {"command":list(map(str,argv)),"exit_status":process.returncode,"seconds":time.monotonic()-before,
             "stdout_sha256":digest(dest/(name+".stdout")),"stderr_sha256":digest(dest/(name+".stderr"))}
    records.append(entry)
    (dest/"commands.json").write_text(json.dumps(records,indent=2)+"\n")
    assert process.returncode==0 and (dest/(name+".stderr")).stat().st_size==0, name

with tempfile.TemporaryDirectory(dir=dest.parent) as temporary:
    work=Path(temporary)
    for name in ("census.hpp","frontier_search.hpp"):
        shutil.copyfile(original/name, work/name)
    shutil.copyfile(here/"trace_sink.hpp",work/"trace_sink.hpp")
    source=(original/"join.cpp").read_text()
    source=insert_once(source,'#include "frontier_search.hpp"','#include "frontier_search.hpp"\n#include "trace_sink.hpp"')
    source=insert_once(source,"class Join {","class Join {\n    TraceSink observer;")
    source=insert_once(source,"            ++coupled;","            ++coupled;\n            observer.pair(left.word, right);")
    source=insert_once(source,"    Word comparisons =","    void closeTrace() { observer.finish(); }\n    Word comparisons =")
    source=insert_once(source,"    Word witnessed = 0;","    join.closeTrace();\n    Word witnessed = 0;")
    (work/"join_trace.cpp").write_text(source)
    compile_args=["c++","-std=c++20","-O3","-Wall","-Wextra","-Werror"]
    execute(compile_args+["join_trace.cpp","-o","join"],work,"build-join",180)
    execute(compile_args+[str(here/"audit.cpp"),"-o","audit"],work,"build-audit",180)
    execute([str(work/"join"),*inputs,"0","4194304"],work,"physical-join",3300)
    lines=(dest/"physical-join.stdout").read_text().splitlines()
    assert len(lines)==2 and list(map(int,lines[0].split()))==expected_counts
    assert list(map(int,lines[1].split()))==expected_histogram
    execute([str(work/"audit")],work,"canonical-audit",1200)
    for name in ("opposed-21-20.uint64le","menus.tsv","minimal.tsv","optimal.tsv"):
        shutil.move(work/name,dest/name)
    trace_join_sha=digest(work/"join_trace.cpp")
    join_order_sha=digest(work/"join-order.bin")
execute([sys.executable,"-I",str(here/"verify.py"),str(dest)],dest,"independent-audit",1800)
files={p.name:{"bytes":p.stat().st_size,"sha256":digest(p)} for p in
       sorted(dest.iterdir()) if p.is_file() and p.name!="receipt.json"}
receipt={"producer":producer,"original_run":47735984559,"original_job":146356054073,
         "source_commit":os.environ.get("GITHUB_SHA"),"source_blobs":source_blobs,
         "instrumented_join_sha256":trace_join_sha,"original_traversal_trace_sha256":join_order_sha,
         "expected_counts":expected_counts,"expected_first_difference_counts":expected_histogram,
         "compiler":subprocess.check_output(["c++","--version"],text=True).splitlines()[0],
         "native_sources":{n:digest(here/n) for n in ("run.py","audit.cpp","trace_sink.hpp","verify.py")},
         "format":"sorted by (left,inward-right), each pair two unsigned 64-bit little-endian words; no header",
         "artifacts":files,"optimization":json.loads((dest/"optimization.json").read_text()),"exit_status":0}
(dest/"receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
print(json.dumps({"trace":files["opposed-21-20.uint64le"],"optimization":receipt["optimization"],
                  "exit_status":0}),flush=True)
