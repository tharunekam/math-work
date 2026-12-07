from pathlib import Path
import tempfile
import subprocess
import sys
here=Path(__file__).resolve().parent
with tempfile.TemporaryDirectory(dir=here.parent) as directory:
    for src in ("multiplicative-rough","independent"):
        exe=Path(directory)/src
        subprocess.run(["g++","-O2","-std=c++17",str(here/(src+".cc")),"-o",str(exe)],check=True)
        for k,(name,h) in enumerate([("zero",59),("one",67),("two",71)]):
            args=(exe,"137",str(k),"100000000") if src=="multiplicative-rough" else (exe,str(h),str(k))
            file=name+".txt" if src=="multiplicative-rough" else "independent-"+name+".txt"
            if subprocess.check_output(args)!=(here/file).read_bytes():raise RuntimeError(file)
            print(file,"verified",flush=True)
subprocess.run([sys.executable,"-I",str(here/"check-positive.py")],check=True)
