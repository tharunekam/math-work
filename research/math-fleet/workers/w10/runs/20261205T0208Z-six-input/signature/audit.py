from pathlib import Path
from subprocess import check_output
import json
out=[]
for x,y in [(1,2),(3,7),(4,9),(6,8)]:
    lines=check_output(['./replay','24000',str(x),str(y)],text=True).splitlines()
    old=json.loads(Path(f'coeff-24000-anchors-12/pair-{x}-{y}.json').read_text())
    assert [list(map(int,s.split())) for s in lines]==old
    out.append([x,y,len(lines)])
    print(out[-1],flush=True)
Path('independent-full-width.json').write_text(json.dumps(out,indent=2)+'\n')
