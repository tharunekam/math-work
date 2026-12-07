set -eu
d=$(cat /tmp/w9061577-mw-dir.txt);h=$(cat /tmp/w77-next-192-dir);cd "$h";mkdir -p covers;cp "$d"/{fixed-thue.gp,compose.gp} covers/
python3 - <<'PY'
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
ids=[int(x) for x in Path('remaining-j.txt').read_text().splitlines()]
def calculate(j):
    gp=f'read("covers/fixed-thue.gp");read("covers/compose.gp");\nj={j};a=-36*j^2;b=216*j^3*(210768-2*j^3+2*j);C=w77AllCoverData(a,b);print(["cases",j,#C]);for(i=1,#C,print(["form",j,i,C[i][1],C[i][2],#polrootspadic(C[i][1],3,12)]));\n'
    p=Path(f'covers/{j}.gp');p.write_text(gp)
    with p.open() as fin,p.with_suffix('.log').open('w') as out:
        z=subprocess.run(['nice','-n','8','timeout','300','gp','-q','-s','85000000','--default','parisizemax=950000000'],stdin=fin,stdout=out,stderr=subprocess.STDOUT)
    p.with_suffix('.exit').write_text(str(z.returncode)+'\n')
with ThreadPoolExecutor(max_workers=3) as ex:list(ex.map(calculate,ids))
PY
echo 'Completed new Selmer case table';grep -h '^\["cases"' covers/*.log|wc -l