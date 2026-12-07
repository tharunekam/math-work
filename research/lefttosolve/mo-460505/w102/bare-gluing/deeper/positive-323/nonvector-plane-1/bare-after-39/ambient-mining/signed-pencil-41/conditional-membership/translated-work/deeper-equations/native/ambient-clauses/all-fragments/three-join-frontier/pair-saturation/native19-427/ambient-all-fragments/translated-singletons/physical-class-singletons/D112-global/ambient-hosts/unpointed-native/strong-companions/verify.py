"""Replay an independent witness from original group rows, vector spaces and signed directions."""
import argparse,csv,hashlib,itertools,json,struct
from pathlib import Path
from functools import cache
here=Path(__file__).resolve().parent
pilot=here.parent.parent/'restored-native-pilot'
def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()
@cache
def op(a,b,k):
    v=0
    for i in range(7):
        v+=((a%3+k*(b%3))%3)*3**i;a//=3;b//=3
    return v
def rep(x):return min(x,op(0,x,-1))
def main():
    p=argparse.ArgumentParser()
    for arg in ['proof','pairs','output']:p.add_argument(arg,type=Path)
    v=p.parse_args()
    plane_file=pilot/'full-export-domain.u16';table=pilot/'full-native.tsv'
    assert digest(plane_file)=='1d691ddb670f3b013c3b93e325521356618cb10dbd1d65590210df6b94514055'
    assert digest(table)=='e3c6799c5f36a1f210a0b28d126a0cd1a6f08a686e38fd98ac48ac7551f41c3f'
    G=plane_file.read_bytes()
    axes=[a for a in range(1,2187) if rep(a)==a]
    lines=v.proof.read_text().splitlines()
    stage,step,count=map(int,lines[0].split())
    marks=[tuple(map(int,s.split())) for s in lines[1:]]
    assert len(marks)==len(set(marks))==len({h for h,q in marks})
    original={}
    for r in csv.DictReader(table.open(),delimiter='\t'):
        g,h,q=(int(r[k]) for k in ('group','host','quad'))
        original.setdefault((h,q),set()).add(g)
    dropped={(h,q) for g,h,q in json.loads((pilot/'unpointed-restamp-908233.json').read_bytes())['dropped_group_rows']}
    assert set(marks)<=original.keys() and set(marks).isdisjoint(dropped)
    fixed={}
    for f in ('D112-signed.txt','D112-compulsory-host.txt'):
        for row in (pilot/f).read_text().splitlines():
            a,y=map(int,row.split());assert a not in fixed or fixed[a]==(y==0);fixed[a]=y==0
    short={a for a,s in fixed.items() if s};ordinary=set();planes=[];groups={}
    P=set(short)
    for h,q in marks:
        a=[axes[i] for i in struct.unpack_from('<13H',G,26*h)]
        k={p for i,p in enumerate(a) if (q>>i)&1};non=set(a)-k
        assert len(set(a))==13 and len(k)==4
        assert all(fixed.get(x,True) for x in k) and all(not fixed.get(x,False) for x in non)
        for x,y in itertools.combinations(a,2):
            assert rep(op(x,y,1)) in a and rep(op(x,y,-1)) in a
        assert not (non&ordinary)
        ordinary.update(non);short.update(k)
        for g in original[h,q]:
            assert g not in groups;groups[g]=(h,q)
        planes.append({'host':h,'quad':q,'axes':a,'marked':sorted(k)})
    assert len(groups)==count and not short&ordinary
    # The branch's compulsory original D112 host has exactly these thirteen labelled directions.
    anchor13={int(line.split()[0]) for line in (pilot/'D112-compulsory-host.txt').read_text().splitlines()}
    assert any(set(p['axes'])==anchor13 for p in planes)
    for a,b in itertools.combinations(planes,2):
        common=set(a['axes'])&set(b['axes'])
        assert len(common)<=1 and common<=short
    edges={tuple(x) for x in json.loads(v.pairs.read_bytes())['normalized_directions']}
    raw=b''.join(struct.pack('<HH',*x) for x in sorted(edges));pairsha=hashlib.sha256(raw).hexdigest()
    assert len(edges)==2987 and pairsha=='84e53fc168d2735e7881004da657cd5deaf599157b874d7947ae659c76cabfe8'
    for x,y in itertools.combinations(sorted(short),2):
        assert (x,y) not in edges and rep(op(x,y,1)) not in short and rep(op(x,y,-1)) not in short
    obj={'sample':323,'qualified_root':'D112=1637','covered_groups':count,'group_marking':dict(sorted(groups.items())),
       'selected_planes':planes,'fixed_shorts':sorted(P),'physical_short_axes':sorted(short),'physical_ordinary_axes':sorted(ordinary),
       'frozen_excluded_signed_markings':len(dropped),'bare_short_pair_set_sha256':pairsha,'bare_short_pairs':len(edges),
       'original_pair_checks':len(planes)*78,'distinct_host_intersections':len(planes)*(len(planes)-1)//2,
       'complete_short_pair_checks':len(short)*(len(short)-1)//2,'input_witness_sha256':digest(v.proof),
       'status':'partial native geometry satisfying the listed signed-domain membership, ordinary-axis, cap and forbidden-pair conditions'}
    v.output.write_text(json.dumps(obj,indent=2)+'\n')
    print('groups',count,'hosts',len(planes),'shorts',len(short),'ordinary',len(ordinary))
if __name__=='__main__':main()
