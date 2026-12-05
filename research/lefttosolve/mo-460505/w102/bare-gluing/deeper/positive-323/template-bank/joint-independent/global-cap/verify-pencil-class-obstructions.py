"""Replay forced equivalences of third points in a plane pencil and minimize its input signed orbits."""
import argparse,hashlib,itertools,json,runpy
from collections import Counter,defaultdict
from pathlib import Path

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for k in ('frontier','implications','trace','mask','nonshort','physical','output'):ap.add_argument('--'+k,type=Path,required=True)
    a=ap.parse_args();g=runpy.run_path(str(a.physical));arm,add,sub,rep=g['arms'],g['add'],g['sub'],g['proj']
    dec=lambda p:json.loads(p.read_bytes());source=dec(a.frontier);base=dict(source['bare']);byid={(c['support'],c['signed_id']):c for c in source['follow']}
    matrix=a.mask.read_bytes();assert hashlib.sha256(matrix).hexdigest()=='4175352d65ff12fbcff83540ee40b2b02b0832cbd8a4273046a71cd53525d7f8'
    never=set(map(int,a.nonshort.read_text().split()));rules=defaultdict(set)
    norm=lambda r,t:(min(arm(r,t)),t)
    for c in dec(a.implications)['certificates']:
        if c['end'] is None:
            for r,t in c['newFacts']:rules[norm(c['d'],c['t'])].add(norm(r,t))
    def tab(facts):
        D=dict(base);queue=list(facts);edges=[]
        for r,t in queue:
            for z in arm(r,t):assert z not in D or D[z]==t;D[z]=t
            for y in rules[r,t]:
                if y not in queue:queue.append(y);edges.append([[r,t],y])
        return D,edges
    def verify(D,d,t,blocks):
        if D.get(d,-1)!=t:return None
        line={0,d,sub(t,d)};assert len(line)==3;ns=never|{r for r,t in D.items()if t}|{rep(t)for t in D.values()if t}
        def noncollinear(points):
            s=add(points[0],add(points[1],points[2]))
            for x,y in itertools.combinations(points,2):
                r=rep(sub(x,y))
                if r in D and D[r]!=s:return ['signed',r,D[r],s]
                if s==0 and r in ns:return ['nonshort',r]
                ix=r*2187+s
                if matrix[ix//8]>>(ix%8)&1:return ['negative',r,s]
        classes={};log=[]
        for x,moves in blocks:
            group=classes.get(x,{x});S=set(line)|group
            assert x not in line
            def close():
                pts=sorted(S)
                for i,v in enumerate(pts):
                    for w in pts[:i]:
                        r=rep(sub(v,w))
                        if r not in D:continue
                        z=sub(D[r],add(v,w))
                        if z not in S:
                            S.add(z);pts.append(z)
                            if len(S)>=28:return
            periods=[]
            for r,tops in moves:
                close()
                if len(S)>=28:break
                if not all(b in S and sub(b,r)in S for b in tops):return None
                if len(set(tops))!=len(tops):return None
                reason=['four']if len(tops)==4 else noncollinear(tops)
                if not reason:return None
                before=list(S);S.update(add(z,r)for z in before);S.update(sub(z,r)for z in before)
                periods.append([r,tops,reason])
                if len(S)>=28:break
            if len(S)<28:close()
            joined=set()
            for y in S-line:joined.update(classes.get(y,{y}))
            log.append({'third_point':x,'start_class':sorted(group),'periods':periods,'signed_hull':sorted(S),'union_class':sorted(joined)})
            if len(joined)>24:return log
            for y in joined:classes[y]=joined
        return None
    rows=[];positives=[];bank=defaultdict(list);examples={};hist=Counter();calls=0
    for l in a.trace.read_text().splitlines():
        vals=list(map(int,l.split()));i,s,n,c,peak=vals[:5];rows.append([i,s,n,c,peak]);hist[peak]+=1;calls+=n
        if not c:continue
        d,t,num=vals[5:8];at=8;blocks=[]
        for _ in range(num):
            x,m=vals[at:at+2];at+=2;moves=[]
            for _ in range(m):
                r,k=vals[at:at+2];at+=2;moves.append([r,vals[at:at+k]]);at+=k
            blocks.append([x,moves])
        assert at==len(vals);facts=sorted({norm(r,t)for r,t in byid[i,s]['new_native_facts']});assert len(facts)==6
        D,edges=tab(facts);result=verify(D,d,t,blocks);assert result
        minimal=[]
        for n0 in range(7):
            for subset in itertools.combinations(facts,n0):
                if any(set(z)<=set(subset)for z in minimal):continue
                DS,inferences=tab(subset);w=verify(DS,d,t,blocks)
                if not w:continue
                minimal.append(subset);bank[subset].append([i,s]);examples.setdefault(subset,{'line':[d,t],'source_implications':inferences,'class_proof':w})
        positives.append({'support':i,'signed_id':s,'line':[d,t],'used_generating_points':blocks,'minimal_premises':minimal})
    assert len(rows)==609
    out={'sample':323,'frontier_size':len(rows),'closure_calls':calls,'newly_excluded':len(positives),'bounded_unclassified':len(rows)-len(positives),'class_size_histogram':dict(hist),
     'results':rows,'certified_obstructions':positives,'clauses':[{'required_extra_projective_defects':k,'signed_placements':bank[k],**examples[k]}for k in sorted(bank)],'trace_sha256':hashlib.sha256(a.trace.read_bytes()).hexdigest(),'ambient_solution':False}
    a.output.write_text(json.dumps(out,separators=(',',':'),sort_keys=True)+'\n')
    print(calls,'closures;',len(positives),'physical obstructions;',len(bank),'sufficient clauses',list(bank))
if __name__=='__main__':main()
