"""Check all 178 minimum-link jobs for ten vertices, top cap 33 and vertex cap 18."""
import base64
import gzip
import hashlib
import json
import subprocess
from pathlib import Path
folder = Path(__file__).resolve().parent
source = (folder.parent / "nine-vertex-peeling" / "five_set_carriers.cpp").read_text()
old="Mask required=0, deficient=0;"
new="Mask required=0, deficient=0, saturated=0;"
assert source.count(old)==1
source=source.replace(old,new)
old="int gap=std::max(0, minimum-vertex_degree[i]);"
new="if (vertex_degree[i]>18) return;\n            if (vertex_degree[i]==18) saturated|=1u<<i;\n            "+old
assert source.count(old)==1
source=source.replace(old,new)
old="if (m>=label_limit || unavailable[j] || (m&required)!=required ||"
new="if (m>=label_limit || unavailable[j] || (m&saturated) || (m&required)!=required ||"
assert source.count(old)==1
source=source.replace(old,new)
assert source.count("n>32") == 1
source = source.replace("n>32", "n>33")
Path("closed33ten.cpp").write_text(source)
subprocess.run(["g++","-pipe","-std=c++20","-O3","-Wall","-Wextra","-Werror","closed33ten.cpp","-o","closed33ten"],check=True)
receipt = json.loads((folder / "scoped-closed32-receipt.json").read_text())
recorded = gzip.decompress(base64.b64decode(receipt["stdout_gzip_base64"]))
assert hashlib.sha256(recorded).hexdigest() == receipt["stdout_sha256"]
records = recorded.decode().splitlines()
lines = records[::2]
assert len(lines) == len(set(lines)) == 178 and len(records) == 356
for n,line in enumerate(lines):
    result=subprocess.run(["./closed33ten","33","50000000"],input=line+"\n",capture_output=True,text=True)
    sample=result.stdout.splitlines()
    if result.returncode or not sample or not sample[-1].startswith("v 10 L ") or " cut 0 " not in sample[-1]:
        raise RuntimeError((n,result.returncode,sample[-3:]))
    assert all(s.startswith("terminal ") for s in sample[:-1])
    assert sample[-1].startswith("v 10 L " + " ".join(line.split()[1:]) + " welded ")
    assert int(sample[-1].split()[-1]) == len(sample) - 1
    print(line, *sample, sep="\n", flush=True)
