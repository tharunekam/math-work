"""Bind all first traces of intersections supporting enough calibrated sites for one representative."""
import json,runpy,sys
from pathlib import Path
P=Path(__file__).parent;T=runpy.run_path(str(P/'trace-intersections.py'))
def necessary(i,fs,ids,threshold):
    own=ids[i];f=fs[i]
    if not f.degrees()[1]:
        return {'i':i,'vertical':True,'alone':False,'support':T['to_trace_factors'](T['single'](f))}
    d={}
    for j,g in enumerate(fs):
        if j==i:continue
        for h in T['project'](f,g):
            if h not in d:d[h]=set(own)
            d[h].update(ids[j])
    return {'i':i,'vertical':False,'alone':len(own)>=threshold,'support':[list(map(str,h)) for h in sorted(d,key=lambda h:(len(h),h)) if len(d[h])>=threshold]}
if __name__=='__main__':
    model,first,count=map(int,sys.argv[1:]);d=P/('components-%d'%model);d.mkdir(exist_ok=True)
    fs,ids=T['polys'](P/('factors-%d.json'%model))
    reps=json.loads((P/('orbits-%d.json'%model)).read_text())['orbits'];threshold=[10,6][model]
    for k in range(first,min(len(reps),first+count)):
        out=d/('sector-%04d.json'%k)
        if not out.exists():
            r=necessary(reps[k][0],fs,ids,threshold);tmp=out.with_suffix('.tmp');tmp.write_text(json.dumps(r,separators=(',',':'))+'\n');tmp.rename(out)
