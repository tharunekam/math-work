"""Close isolated exceptions on norm curves that alone carry enough observer IDs.
For every population-sized subset pick three generically different distances beyond
the six old chords. At any admissible specialization one of 21 equalities must hold.
"""
import itertools,json,runpy,sys
from pathlib import Path
P=Path(__file__).parent;T=runpy.run_path(str(P/'trace-intersections.py'));C=T['C']
def frame(raw):
    a=min(i for z in raw for i,j,c in z);b=min(j for z in raw for i,j,c in z)
    return [C.from_dict({(i-a,j-b):int(c) for i,j,c in z}) for z in raw]
def dimension_one(model,index,swap=False,coordinates=None):
    bank=json.loads((P/('factors-%d.json'%model)).read_text())['factors'];d=json.loads((coordinates if coordinates is not None else P/('generic-%d.json'%model)).read_text());row=bank[index]
    if swap:
        row={**row,'poly':[[b,a,c] for a,b,c in row['poly']]}
        d['pins']=[[b,a] for a,b in d['pins']]
        d['coordinates']={j:[[[b,a,c] for a,b,c in t] for t in z] for j,z in d['coordinates'].items()}
    f=C.from_dict({(a,b):int(c) for a,b,c in row['poly']});k=[10,6][model]
    if not f.degrees()[1]:return {'component':index,'vertical':True,'support':[list(map(str,z)) for z in T['to_trace_factors'](T['single'](f))]}
    coords=[]
    for a,b in d['pins']:coords.append(frame([[[a,b,1]],[[-a,-b,1]],[[0,0,1]]]))
    for j in row['ids']:coords.append(frame(d['coordinates'][str(j)]))
    assert all(h%f for _,_,h in coords)
    labels=[];classes=[];edges={};basis=[]
    def diff(i,j):return (labels[i][0]*labels[j][1]-labels[j][0]*labels[i][1])%f
    for i,(x,y,h) in enumerate(coords):
        for j,(z,w,g) in enumerate(coords[:i]):
            e=len(labels);labels.append((((x*g-z*h)*(y*g-w*h))%f,(h*g)**2%f));edges[i,j]=e
            group=next((n for n,src in enumerate(basis) if not diff(e,src)),None)
            if group is None:group=len(basis);basis.append(e)
            classes.append(group)
        if i==4:assert len(basis)==6
    old=basis[:6];oblig=set();templates=set();miss=[];sets=0
    for extra in itertools.combinations(range(5,len(coords)),k):
        sets+=1;subset=list(range(5))+list(extra);seen=set(range(6));chosen=[]
        for n,i in enumerate(subset):
            for j in subset[:n]:
                e=edges[i,j];t=classes[e]
                if t not in seen:
                    seen.add(t);chosen.append(e)
                    if len(chosen)==3:break
            if len(chosen)==3:break
        if len(chosen)<3:miss.append([row['ids'][i-5] for i in extra]);continue
        templates.add(tuple(chosen))
    for choice in templates:
        for i,e in enumerate(choice):
            for a in old+list(choice[:i]):oblig.add(tuple(sorted([e,a])))
    support=set()
    for a,b in sorted(oblig):
        eq=diff(a,b);assert eq
        if not eq.is_constant():support.update(T['project'](f,eq))
    return {'component':index,'vertical':False,'ids':row['ids'],'subsets':sets,'nineDistanceWitnesses':len(templates),'testedEqualities':len(oblig),'uncoveredSubsets':miss,'support':[list(map(str,h)) for h in sorted(support,key=lambda h:(len(h),h))]}
if __name__=='__main__':
    m=int(sys.argv[1]);ids=json.loads((P/('generic-%d.json'%m)).read_text())['indices'];first=int(sys.argv[2]);end=int(sys.argv[3]);folder=P/('generic-%d'%m);folder.mkdir(exist_ok=True)
    for idx in ids[first:end]:
        f=folder/('row-%04d.json'%idx)
        if not f.exists():
            r=dimension_one(m,idx);tmp=f.with_suffix('.tmp');tmp.write_text(json.dumps(r,separators=(',',':'))+'\n');tmp.rename(f)
