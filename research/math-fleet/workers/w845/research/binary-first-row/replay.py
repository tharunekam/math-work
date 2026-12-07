from pathlib import Path
import subprocess
import sys
import tempfile

here=Path(__file__).resolve().parent
classes=(("period",10,66),("walsh",1,58),("difference",5,70),("anf",2,52),("anf",3,99))
with tempfile.TemporaryDirectory(dir=here.parent) as base:
    for method in ("primary","inverse"):
        exe=Path(base)/method
        subprocess.run(["g++","-O3","-std=c++17",str(here/(method+".cc")),"-o",str(exe)],check=True)
        for family,d,last in classes:
            result=subprocess.check_output([str(exe),family,str(d),"99"])
            name=f"{method}-{family}{d}.txt"
            assert result==(here/name).read_bytes(),name
            assert int(result.splitlines()[0].split()[-1])==last
            print(name,"verified",flush=True)
subprocess.run([sys.executable,"-I",str(here/"check.py")],check=True)
