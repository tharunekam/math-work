from pathlib import Path
import subprocess
import sys
import tempfile
here=Path(__file__).resolve().parent

def check(cmd,expected):
    actual=subprocess.check_output(list(map(str,cmd)),stderr=subprocess.DEVNULL)
    if actual!=(here/expected).read_bytes():
        raise RuntimeError("mismatch: "+expected)
    print(expected,"verified",flush=True)

with tempfile.TemporaryDirectory(dir=here.parent) as tmp:
    for source,tests in [("rotation-long",[(137,1,"primary-one.txt"),(113,2,"primary-two.txt")]),
                        ("rotation-independent",[(67,1,"independent-one.txt"),(71,2,"independent-two.txt")])]:
        exe=Path(tmp)/source
        subprocess.run(["g++","-std=c++17","-O2",str(here/(source+".cc")),"-o",str(exe)],check=True)
        for n,k,file in tests:
            check([exe,n,k],file)
    check([sys.executable,"-I",here/"exact-examples.py"],"exact-examples.json")
