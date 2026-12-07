from pathlib import Path
import subprocess
import sys
import tempfile

here=Path(__file__).resolve().parent
with tempfile.TemporaryDirectory(dir=here.parent) as directory:
    for name,opts,H in (("primary",["-O1","-fno-inline"],83),("inverse",["-O2"],82)):
        exe=Path(directory)/name
        subprocess.run(["g++","-std=c++17",*opts,str(here/(name+".cc")),"-o",str(exe)],check=True)
        raw=subprocess.check_output([str(exe),"anf","3",str(H)])
        assert raw==(here/(name+".txt")).read_bytes(),name
        assert int(raw.splitlines()[0].split()[-1])==81
        print(name,"verified",flush=True)
subprocess.run([sys.executable,"-I",str(here/"check-witness.py"),str(here/"exact-81.txt")],check=True)
