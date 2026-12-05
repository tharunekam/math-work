"""Compile the selected rule using precisely the shared original 218-board search primitives."""
from pathlib import Path
import subprocess
import sys
import tempfile

here=Path(__file__).resolve().parent
base=(here.parent/'upstream/search.cpp').read_text()
base=base.split('struct MeasuredRow',1)[0]
rule=Path(sys.argv[1]).read_text()
if '#undef main' in rule:
    rule=rule.split('#undef main',1)[1]
with tempfile.TemporaryDirectory() as folder:
    source=Path(folder)/'search.cpp'
    source.write_text(base+'\n'+rule)
    subprocess.run(['g++','-std=c++20','-O1','--param','ggc-min-expand=5','--param','ggc-min-heapsize=8192','-fno-var-tracking','-march=x86-64-v3',str(source),'-o',sys.argv[2]],check=True)
