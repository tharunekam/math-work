set -eu
r=/workspaces/w9061574;v=5e5b060afa6a3f34c4f30df3f6f9dd43bb7cff4a;p=research/math-fleet/workers/w9061577/research/fixed-sum-descent/good-sweep.gp;h=$(cat /tmp/w77-next-192-dir);cd "$h";mkdir -p good;git -C "$r" show "$v:$p" >good/good-sweep.gp
python3 - <<'PY'
from concurrent.futures import ThreadPoolExecutor
import subprocess
from pathlib import Path
def worker(arg):
    n,j=arg;f=Path('good')/f'{n}_{j}.gp';f.write_text(f'read("good/good-sweep.gp");\nprint(w77GoodSweep({n},{j}));\n')
    with f.open() as fin,f.with_suffix('.log').open('w') as out:
        z=subprocess.run(['nice','-n','8','timeout','180','gp','-q','-s','65000000','--default','parisizemax=800000000'],stdin=fin,stdout=out,stderr=subprocess.STDOUT)
    f.with_suffix('.exit').write_text(str(z.returncode)+'\n')
ids=[(45,5),(8782,-19)]+[(8782,int(j)) for j in Path('remaining-j.txt').read_text().splitlines()]
with ThreadPoolExecutor(max_workers=3) as pool:list(pool.map(worker,ids))
PY
grep -h '^\[' good/*.log|cut -d'"' -f2|sort|uniq -c;cat good/8782_-19.log|tail -2|cut -c1-225