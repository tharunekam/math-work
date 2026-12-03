from pathlib import Path
import subprocess,itertools
p=Path(__file__).resolve().parent
out=p/'eight-proof/ap-only'
cube=list(map(int,(p/'comparison/eight/assumptions.txt').read_text().split()))
for k in range(8):
    c=[a for j,a in enumerate(cube) if j!=k]
    f=out/f'omit-{cube[k]}.txt';f.write_text(' '.join(map(str,c))+'\n')
    with (out/f'omit-{cube[k]}.log').open('w') as o:
        subprocess.run([str(p/'hitting'),str(out/'interval-0-277.cnf'),'2','cube',str(f)],cwd=out,stdout=o,timeout=4)
