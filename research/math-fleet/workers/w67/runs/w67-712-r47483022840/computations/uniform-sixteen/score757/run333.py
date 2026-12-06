"""Generate the complete four- through seven-hole rosters and run two checkers."""
from pathlib import Path
import subprocess
import sys
import tempfile

here=Path(__file__).resolve().parent
with tempfile.TemporaryDirectory(dir=here) as name:
    work=Path(name)
    for source,program in [('hole_shapes.cpp','shapes'),('native_check.cpp','check')]:
        subprocess.run(['g++','-pipe','-std=c++20','-O3','-Wall','-Wextra','-pedantic',str(here/source),'-o',str(work/program)],check=True)
    (work/'0.txt').write_text(' '.join(['0']*16)+'\n')
    for h in range(1,8):
        source=work/f'{h-1}.txt'
        target=work/f'{h}.txt'
        with source.open('rb') as inp,target.open('wb') as out:
            subprocess.run([str(work/'shapes'),str(h)],stdin=inp,stdout=out,check=True)
        if h>=4:
            for command in [[str(work/'check'),str(h)],[sys.executable,str(here/'check_residual.py'),str(h)]]:
                with target.open('rb') as inp:
                    subprocess.run(command,stdin=inp,check=True)
