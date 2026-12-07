import math,json,subprocess
from pathlib import Path
abc=(1,2,53)
marks=(1,8,12,25,840)
values=[0,53,104,6,106,106,1]
for x in marks:
    value=math.prod(1+a*x for a in abc)
    y=math.isqrt(value)
    assert y*y==value
    values.extend((106+106*x,106*y,1))
Path('rstation-positive-control.tsv').write_text(' '.join(map(str,values))+'\n')
subprocess.run(['./rstation-group-general','rstation-positive-control.tsv','rstation-positive-control','0'],check=True)
hits=[]
for line in Path('rstation-positive-control-hits.tsv').read_text().splitlines():
    row=list(map(int,line.split()))
    if tuple(row[1:4])==abc:
        assert row[4]==5 and row[5::2]==list(marks)
        hits.append(row)
assert len(hits)==1
print(json.dumps({'abc':abc,'marks':marks,'recovered':len(hits)}),flush=True)
