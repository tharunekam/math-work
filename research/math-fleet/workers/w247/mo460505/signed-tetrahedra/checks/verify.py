"""Replay every certificate using the numeric block and ambient line tables."""
import hashlib,json,sys
from pathlib import Path
from itertools import combinations,product
def check(m,base):
    rows=[tuple(map(int,r.split())) for r in (base/'directions.txt').read_text().splitlines()]
    ls={tuple(map(int,r.split())) for r in (base/'ambient-lines.txt').read_text().splitlines()}
    def line(a,b,c):return tuple(sorted((a,b,c))) in ls
    def body(p):return {0}|{2*d-j for d in rows[p] for j in (0,1)}
    def replay(w):
        pts=set(w['seed']);gset=set(w['planes']);active=set()
        assert len(gset)==4 and len(pts)==3
        for a,b,c,g in w['steps']:
            assert a in pts and b in pts and c not in pts and line(a,b,c)
            if 0 not in (a,b,c):
                assert g in gset and {a,b,c}<=body(g);active.add(g)
            else:assert g==-1
            pts.add(c)
        assert len(pts)>=14 and active==gset
    q=json.loads(Path(m+'-packages.json').read_text());used=set();floor=0
    for package in q['packages']:
        pairs=[tuple(p) for p in package['pairs']]; support={x for p in pairs for x in p}
        assert len(support)==2*len(pairs) and not support&used and len(pairs)>1
        assert len(package['witnesses'])==len(pairs)*(len(pairs)-1)//2
        assert {tuple(sorted(w['planes'])) for w in package['witnesses']}=={tuple(sorted(p+q)) for p,q in combinations(pairs,2)}
        for w in package['witnesses']:replay(w)
        assert package['lower_bound']==len(pairs)-1;floor+=len(pairs)-1;used|=support
    assert floor==q['required_changed_root_planes']
    ff=json.loads(Path(m+'-flips.json').read_text());mask=rhs=0;cnt=0;num_config=0
    universe=set()
    for eq in ff['xor_certificate']:
        A,B,C,D=eq['planes'];P=(A,B,C,D);universe.update(P)
        edges=list(combinations(range(4),2));coords=[];var_index={}
        for j,(i,k) in enumerate(edges):
            x,=set(rows[P[i]])&set(rows[P[k]]);coords.append(x)
            for h in (i,k):var_index[6*P[h]+rows[P[h]].index(x)]=(j,h)
        assert len(set(coords))==6
        idx=eq['variables'];assert len(idx)==6 and len(set(idx))==6
        v=sum(1<<j for j in idx);mask^=v;rhs^=eq['rhs']
        # Each of the three internal directions appears at its two ends,
        # so flipping the reference sign on any directed pair cancels.
        grouped={}
        for j in idx:
            edge,at=var_index[j];grouped.setdefault(edge,[]).append(at)
        assert len(grouped)==3 and all(set(v)==set(edges[e]) and 0 not in v for e,v in grouped.items())
        for flips in range(64):
            if sum(flips>>e&1 for e in grouped)%2==eq['rhs']:continue
            # Gauge the endpoint flip at the smaller local plane to zero.
            # The other six relative sign bits and all 64 globally selected
            # signed endpoints then range over every physical configuration.
            for endpoints in range(64):
                truth=[]
                for i,p in enumerate(P):
                    t=[]
                    for e,(h,k) in enumerate(edges):
                        if i not in (h,k):continue
                        bit=(endpoints>>e&1)^((flips>>e&1) if i==k else 0)
                        t.append(2*coords[e]-bit)
                    truth.append(line(*t))
                if truth==[False,True,True,True]:break
            else:raise AssertionError(('unjustified equation',eq,flips))
            num_config+=1
        cnt+=1
    assert mask==0 and rhs==1 and cnt>0
    return {'root_planes':len(rows),'physical_lines':len(ls),'fixed_gluing_changes_required':floor,'xor_equations_in_core':cnt,'root_planes_in_xor_core':len(universe),'inconsistent_relative_sign_assignments_checked':num_config,'directions_sha256':hashlib.sha256((base/'directions.txt').read_bytes()).hexdigest(),'ambient_sha256':hashlib.sha256((base/'ambient-lines.txt').read_bytes()).hexdigest()}
if __name__=='__main__':
    print(json.dumps({m:check(m,Path('../model'+m+'/model')) for m in sys.argv[1:]},indent=2))
