"""Exact finite H-section test for the exterior-pivot Golay model (one to three added weight-three points)."""
import itertools,json
from collections import Counter,defaultdict
from pathlib import Path
ROOT=Path(__file__).resolve().parent
C=tuple(json.loads((ROOT/'golay-support.json').read_bytes())['projective_ray_numbers']); MAX=set(C[:3]);LIGHT=set(C[3:]);

def add(x,y):return sum(((x//3**i+y//3**i)%3)*3**i for i in range(6))
NEG=[add(x,x) for x in range(729)]
RAYS=[x for x in range(1,729) if x<NEG[x]]
SEC={}
for x,y in itertools.combinations(RAYS,2):
    u=add(x,y);v=add(x,NEG[y]);SEC[x,y]=SEC[y,x]=(min(u,NEG[u]),min(v,NEG[v]))

def geometric_rows(points):
    marks=set(points);chords=defaultdict(list)
    for x,y in itertools.combinations(points,2):
        for k in SEC[x,y]:
            if k in marks:return None
            chords[k].append((x,y))
    quads={tuple(sorted(a+b)) for pairs in chords.values() for a,b in itertools.combinations(pairs,2)}
    return sorted(quads)

def section_options(extra):
    points=C+tuple(extra);allq=geometric_rows(points)
    if allq is None:return []
    p=len(extra)-1;valid=[];required={frozenset((a,x)) for a in MAX for x in points if x!=a}
    forced={q for q in allq if len(MAX.intersection(q))>=2};
    if len(forced)>p:return []
    for opt in itertools.combinations([q for q in allq if q not in forced],p-len(forced)):
        hosts=sorted([*forced,*opt]);middle=list(map(set,hosts))
        if any(len(a&b)>1 for a,b in itertools.combinations(middle,2)):continue
        inside={k:sum(k in q for q in hosts) for k in points}
        if any(2*inside[a]<len(extra)-1 for a in MAX):continue
        if any(inside[x]>3 for x in LIGHT):continue
        ordinary=set();host_edges=set();ok=True
        for h in hosts:
            occupied=set(idx for pair in itertools.combinations(h,2) for idx in SEC[pair]);assert len(occupied)==9
            if ordinary&occupied:ok=False;break
            ordinary.update(occupied);host_edges.update(frozenset(e) for e in itertools.combinations(h,2))
        if not ok:continue
        ext=required-host_edges
        for e in ext:
            s=set(SEC[tuple(e)]);
            if ordinary&s:ok=False;break
            ordinary.update(s)
        if not ok:continue
        if any(inside[y]+sum(y in e for e in ext)>3*(1 if y in LIGHT else 4 if y in MAX else 3) for y in points):continue
        valid.append(hosts)
    return valid

def main():
    summary={}
    for t in [1,2,3]:
        counts=Counter();labeled_count=0;first=None;kept=[]
        for extra,orbsize in json.loads((ROOT/f'section-orbits-{t}.json').read_bytes()):
            v=section_options(extra)
            if v:
                kept.append([extra,orbsize,len(v)]);labeled_count+=orbsize*len(v);counts[tuple(sorted(map(len,v[0])))]+=1
                if first is None:first={'extra':extra,'internal_hosts':v[0]}
        summary[t]={'surviving_increment_orbits':len(kept),'surviving_point_sets':sum(k[1] for k in kept),'labeled_point_and_host_systems':labeled_count,'one_H_section':first,'surviving_orbits':kept};print(t,len(kept),summary[t]['surviving_point_sets'],labeled_count,first,flush=True)
    (ROOT/'small-section-results.json').write_text(json.dumps(summary,separators=(',',':'))+'\n')
if __name__=='__main__':main()
