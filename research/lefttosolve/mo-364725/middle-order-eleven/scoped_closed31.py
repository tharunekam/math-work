"""Restrict the known closed-family search to the only remaining f31 incidence range."""
import subprocess,sys
from pathlib import Path
folder=Path(__file__).resolve().parent
source=(folder.parent/"nine-vertex-peeling"/"five_set_carriers.cpp").read_text()
old="Mask required=0, deficient=0;"
new="Mask required=0, deficient=0, saturated=0;"
assert source.count(old)==1
source=source.replace(old,new)
old="int gap=std::max(0, minimum-vertex_degree[i]);"
new="if (vertex_degree[i]>16) return;\n            if (vertex_degree[i]==16) saturated|=1u<<i;\n            "+old
assert source.count(old)==1
source=source.replace(old,new)
old="if (m>=label_limit || unavailable[j] || (m&required)!=required ||"
new="if (m>=label_limit || unavailable[j] || (m&saturated) || (m&required)!=required ||"
assert source.count(old)==1
source=source.replace(old,new)
Path("closed31ten.cpp").write_text(source)
subprocess.run(["g++","-pipe","-std=c++20","-O3","-Wall","-Wextra","-Werror","closed31ten.cpp","-o","closed31ten"],check=True)
lines=[x for x in (folder/"closed31-links.txt").read_text().splitlines() if x.split()[0]=="10" and 11<=len(x.split())<=16]
assert len(lines)==85
for n,line in enumerate(lines):
    result=subprocess.run(["./closed31ten","31","30000000"],input=line+"\n",capture_output=True,text=True)
    sample=result.stdout.splitlines()
    if result.returncode or not sample or not sample[-1].startswith("v 10 L ") or " cut 0 " not in sample[-1]:
        raise RuntimeError((n,result.returncode,sample[-3:]))
    print(line,result.stdout.rstrip(),sep="\n",flush=True)
