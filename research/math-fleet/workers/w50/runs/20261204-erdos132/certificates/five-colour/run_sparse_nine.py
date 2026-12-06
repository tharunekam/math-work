"""Execute the sparse nine-site searches and retain their exact finite inputs and counters."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

root=Path.cwd()
packet=root/"driver"/"research/math-fleet/workers/w50/runs/20261204-erdos132/certificates/five-colour"
primary=root/"published/seven-distances/certificates"
selected=root/"selected"
selected.mkdir()
hashes={
  "L5.json": "05b8d5e7967c2a694f893eee6e7624f53e55671b5deb1e0abd679cca60811ab7",
  "L6.json": "e0e78c34dde9ba90430b18cc3d81bbf24ecee4c318b7626d1c7c51239a3a9147",
  "L7.json": "20c9ee087b99a82c3ddf145f62c31afb78ffa96cd09128c26c419996574acb6c"
}
tsv=selected/"keepers.tsv"
with tsv.open("w") as out:
    for name,digest in hashes.items():
        raw=(primary/name).read_bytes()
        if hashlib.sha256(raw).hexdigest()!=digest:
            raise ValueError("primary catalogue bytes differ: "+name)
        table=json.loads(raw)
        for row in table["patterns"]:
            if max(row)<5:
                print(table["n"],"".join(map(str,row)),file=out)
    rows=(packet/"seven-site-five-obstruction-words.json").read_bytes()
    if hashlib.sha256(rows).hexdigest()!="560d8d008e93d2956df6465df71798cc8417994d62984f2885d4cd235e82fc37":
        raise ValueError("wrong sites of the new geometric cuts")
    for row in json.loads(rows):
        print(-7,"".join(map(str,row)),file=out)
assert len(json.loads(rows))==30
mode,first,last=map(int,sys.argv[1:])
binary=selected/"rare_nine"
subprocess.run(["g++","-O3","-std=c++17",str(packet/"rare_nine_prefix_probe.cpp"),"-o",str(binary)],check=True)
cmd=[str(binary),str(tsv),str(mode),str(first),str(last),"1",str(selected/"chosen-six.tsv")]
result=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
print(result.stdout,flush=True)
result.check_returncode()
(selected/"search.log").write_text(result.stdout)
report={"primary":"f60293a1805d5574a842e128c09d9d1d884dc78c","mode":mode,"roots":[first,last],
        "keep_sha256":hashes,"solver_sha256":hashlib.sha256((packet/"rare_nine_prefix_probe.cpp").read_bytes()).hexdigest(),
        "command":cmd,"output_sha256":hashlib.sha256((selected/"chosen-six.tsv").read_bytes()).hexdigest(),
        "stdout":result.stdout,"status":"Exact integer exploration; Lean exhaustiveness requires separate grading."}
(selected/"result.json").write_text(json.dumps(report,indent=2)+"\n")
