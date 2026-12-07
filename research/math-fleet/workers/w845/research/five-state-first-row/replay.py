from pathlib import Path
import subprocess
import sys
import tempfile

here=Path(__file__).resolve().parent
with tempfile.TemporaryDirectory(dir=here.parent) as folder:
    for src,args in [("dfao-plus", [("2","5","0"),("2","5","1")]),
                     ("independent", [("59","0"),("53","1")])]:
        exe=Path(folder)/src
        subprocess.run(["g++","-O2","-std=c++17",str(here/(src+".cc")),"-o",str(exe)],check=True)
        for i,mode in enumerate(("msd","lsd")):
            rcpt=here/(src+"-"+mode+".txt")
            out=subprocess.check_output([str(exe),*args[i]],stderr=subprocess.DEVNULL)
            if out!=rcpt.read_bytes():
                raise RuntimeError(rcpt.name)
            print(rcpt.name,"verified",flush=True)
