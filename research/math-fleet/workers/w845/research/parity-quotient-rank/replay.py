from pathlib import Path
import subprocess
import sys
import tempfile
here=Path(__file__).resolve().parent
with tempfile.TemporaryDirectory(dir=here.parent) as directory:
    for source,horizons in (("recurrence",(47,79,79)),("interpolation",(47,59,67))):
        exe=Path(directory)/source
        subprocess.run(["g++","-O2","-std=c++17",str(here/(source+".cc")),"-o",str(exe)],check=True)
        for d,H in zip((4,7,8),horizons):
            file=here/f"{source}-{d}.txt"
            data=subprocess.check_output([str(exe),str(d),str(H)])
            if data!=file.read_bytes():raise RuntimeError(file.name)
            tokens=data.decode().splitlines()[0].split()
            result=dict(zip(tokens[::2],map(int,tokens[1::2])))
            assert (d==4 and result["pass43"]==0) or (d in (7,8) and result["max"]=={7:46,8:58}[d])
            print(file.name,"verified",flush=True)
subprocess.run([sys.executable,"-I",str(here/"check-examples.py")],check=True)
