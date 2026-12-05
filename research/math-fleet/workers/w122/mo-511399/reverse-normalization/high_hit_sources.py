"""Build origin-free monic point sources from the W122 checked high-hit models."""
from fractions import Fraction
from math import prod
from pathlib import Path
import gzip,json,sys

def collect(paths,minimum):
    models={}
    for path in paths:
        p=Path(path);raw=gzip.decompress(p.read_bytes()).decode() if p.suffix=='.gz' else p.read_text()
        for line in raw.splitlines():
            row=json.loads(line)
            if row.get('status')!='completed':continue
            abc=tuple(row['abc']);xs=models.setdefault(abc,{})
            for x,y in row['marks']:
                assert y*y==prod(1+a*x for a in abc);xs[x]=y
    result=[]
    for abc,marks in sorted(models.items()):
        if len(marks)<minimum:continue
        a,b,c=abc;C=a*b*c
        result.append({'id':'w122-'+'-'.join(map(str,abc)),'roots':sorted([-a*b,-b*c,-a*c]),'points':[[0,C],*[[C*x,C*y] for x,y in sorted(marks.items())]]})
    return result
if __name__=='__main__':
    out=sys.argv[1];models=collect(sys.argv[3:],int(sys.argv[2]));Path(out).write_text(json.dumps(models,separators=(',',':'))+'\n');print('models',len(models),'marked-source-points',sum(len(z['points']) for z in models))
