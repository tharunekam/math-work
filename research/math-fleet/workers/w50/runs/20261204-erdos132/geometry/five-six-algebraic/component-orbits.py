"""Group norm components by integral torus symmetries of the five unlabeled pins."""
import itertools,json,sys
from pathlib import Path
def canonical(poly):
    a=min(x for x,y,c in poly);b=min(y for x,y,c in poly)
    t=sorted((x-a,y-b,int(c)) for x,y,c in poly)
    sign=1 if t[0][2]>0 else -1
    return tuple((x,y,c*sign) for x,y,c in t)
def group(pins):
    P=set(pins);U,V=pins.index((1,0)),pins.index((0,1))
    assert pins[0]==(0,0)
    maps=[]
    for a,b,c in itertools.permutations(pins,3):
        u,v=(b[0]-a[0],b[1]-a[1]),(c[0]-a[0],c[1]-a[1])
        if abs(u[0]*v[1]-u[1]*v[0])!=1:continue
        if {(a[0]+u[0]*i+v[0]*j,a[1]+u[1]*i+v[1]*j) for i,j in pins}==P:maps.append([a,u,v])
    return maps
def orbits(rows,pins):
    ids={canonical(r['poly']):i for i,r in enumerate(rows)}
    maps=group(pins);out={}
    for src,i in ids.items():
        reps=[]
        for a,u,v in maps:
            dst=canonical([(x*u[0]+y*v[0],x*u[1]+y*v[1],c) for x,y,c in src])
            if dst in ids:reps.append(ids[dst])
        rep=min(reps,key=lambda j:(len(rows[j]['ids']),len(rows[j]['poly']),j))
        out.setdefault(rep,[]).append(i)
    return {'pinSymmetries':maps,'orbits':[[i,out[i]] for i in sorted(out)]}
if __name__=='__main__':
    model=int(sys.argv[1]);directory=Path(__file__).parent
    rows=json.loads((directory/('factors-%d.json'%model)).read_text())['factors']
    pins=[tuple(p[:2]) for p in json.loads((directory.parent/'five-intermediate-chords/cover-6.json').read_text())['terminal'][model]['P']]
    out=orbits(rows,pins);open(directory/('orbits-%d.json'%model),'w').write(json.dumps(out,separators=(',',':'))+'\n')
    print(len(out['pinSymmetries']),len(out['orbits']),max(len(rows[i]['ids']) for i,orb in out['orbits']))
