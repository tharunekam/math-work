"""Compile a pivot-only search variant without changing any deduction or branch rule."""
from pathlib import Path
import subprocess
import sys
import tempfile

source_root=Path(sys.argv[1])
additions=Path(sys.argv[2])
output=Path(sys.argv[3])
shared=(source_root.parent/"upstream"/"search.cpp").read_text().split("struct MeasuredRow",1)[0]
rule=(source_root/"pair_neighborhood.cpp").read_text()
entry="void search(State state"
choice="        if (index<plan.size()) {"
assert rule.count(entry)==rule.count(choice)==1
rule=rule.replace(entry, additions.read_text()+"\n"+entry)
rule=rule.replace(choice,"        point=weighted_pivot(state,open,free,graph,point);\n"+choice)
with tempfile.TemporaryDirectory() as folder:
    src=Path(folder)/"weighted.cpp"
    src.write_text("#include <cstdlib>\n"+shared+"\n"+rule)
    subprocess.run(["g++","-std=c++20","-O1","--param","ggc-min-expand=5","--param","ggc-min-heapsize=8192",
                    "-fno-var-tracking","-march=x86-64-v3",str(src),"-o",str(output)],check=True)
