"""Replay all 178 minimum-link jobs of the ten-vertex degree-17 bounded census."""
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
new="if (vertex_degree[i]>17) return;\n            if (vertex_degree[i]==17) saturated|=1u<<i;\n            "+old
assert source.count(old)==1
source=source.replace(old,new)
old="if (m>=label_limit || unavailable[j] || (m&required)!=required ||"
new="if (m>=label_limit || unavailable[j] || (m&saturated) || (m&required)!=required ||"
assert source.count(old)==1
source=source.replace(old,new)
Path("closed32ten.cpp").write_text(source)
subprocess.run(["g++","-pipe","-std=c++20","-O3","-Wall","-Wextra","-Werror","closed32ten.cpp","-o","closed32ten"],check=True)
receipt = json.loads((folder / "scoped-closed32-receipt.json").read_text())
recorded = gzip.decompress(base64.b64decode(receipt["stdout_gzip_base64"]))
assert hashlib.sha256(recorded).hexdigest() == receipt["stdout_sha256"]
records = recorded.decode().splitlines()
lines = records[::2]
assert len(lines) == len(set(lines)) == 178 and len(records) == 356
for n,line in enumerate(lines):
    result=subprocess.run(["./closed32ten","32","30000000"],input=line+"\n",capture_output=True,text=True)
    sample=result.stdout.splitlines()
    if result.returncode or not sample or not sample[-1].startswith("v 10 L ") or " cut 0 " not in sample[-1]:
        raise RuntimeError((n,result.returncode,sample[-3:]))
    assert sample == [records[2*n+1]], (line, sample)
    print(line, sample[0], sep="\n", flush=True)
