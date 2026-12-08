"""Factor each signed calibrated-observer norm and remove components forbidden by its prefix."""
import json,sys
from pathlib import Path
from flint import fmpz_mpoly_ctx
C=fmpz_mpoly_ctx.get(('u','v'))
def to_poly(t):
    a=min(x[0] for x in t);b=min(x[1] for x in t)
    return C.from_dict({(i-a,j-b):int(c) for i,j,c in t})
def encode(p):return [[a,b,str(c)] for (a,b),c in sorted(p.to_dict().items())]
def grade(path):
    data={};ids=[]
    for line in open(path):
        row=json.loads(line);norm=to_poly(row['norm']);guards=list(map(to_poly,row['guards']))
        for f,_ in norm.factor()[1]:
            if any(not g%f for g in guards):continue
            key=tuple((int(a),int(b),int(c)) for (a,b),c in sorted(f.to_dict().items()))
            data.setdefault(key,[]).append(row['id'])
        ids.append(row['id'])
    return {'admissibleRows':ids,'factors':[{'poly':[[a,b,str(c)] for a,b,c in k],'ids':data[k]} for k in sorted(data)]}
if __name__=='__main__':
    d=grade(sys.argv[1]);Path(sys.argv[2]).write_text(json.dumps(d,separators=(',',':'))+'\n')
    print(len(d['admissibleRows']),len(d['factors']),sum(len(v['ids']) for v in d['factors']),max(map(lambda v:len(v['ids']),d['factors'])))
