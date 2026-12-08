"""Retain only new exact coordinate charts for a further exhaustive denominator band."""
import argparse,json
from pathlib import Path

q=argparse.ArgumentParser(description=__doc__)
q.add_argument('--previous',nargs='+',required=True,type=Path)
q.add_argument('--current',type=Path,required=True,help='chart prefix')
q.add_argument('--out',type=Path,required=True,help='chart prefix')
a=q.parse_args()
def key(row):return json.dumps(row,separators=(',',':'))
done={key(row) for p in a.previous for row in json.loads(p.read_text())}
cs=json.loads(Path(str(a.current)+'.charts.json').read_text())
source=Path(str(a.current)+'.in').read_text().splitlines()
rows=[];native=[]
for i,(c,line) in enumerate(zip(cs,source,strict=True)):
    if key(c) in done:continue
    rest=line.split(' ',1)[1]
    native.append(f'{len(rows)} {rest}');rows.append(c)
Path(str(a.out)+'.charts.json').write_text(json.dumps(rows,separators=(',',':'))+'\n')
Path(str(a.out)+'.in').write_text('\n'.join(native)+'\n')
print(len(rows),'new charts from',len(cs))
