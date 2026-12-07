from pathlib import Path
import subprocess
import sys
import tempfile

here=Path(__file__).resolve().parent
with tempfile.TemporaryDirectory(dir=here.parent) as temporary:
    for name,flags,args in (("primary",["-O1","-fno-inline"],["3","99","43","0"]),("inverse",["-O2"],["anf","3","83"])):
        exe=Path(temporary)/name
        subprocess.run(["g++","-std=c++17",*flags,str(here/(name+".cc")),"-o",str(exe)],check=True)
        raw=subprocess.check_output([str(exe),*args])
        assert raw==(here/(name+".txt")).read_bytes(),name
        assert int(raw.splitlines()[0].split()[-1])==82
        print(name,"verified",flush=True)
subprocess.run([sys.executable,"-I",str(here/"check-witness.py"),str(here/"exact-81.txt")],check=True)
