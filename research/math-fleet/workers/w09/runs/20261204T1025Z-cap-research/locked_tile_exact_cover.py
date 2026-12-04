"""Bitset Algorithm X on the new ten-edge motif model, independent of numerical MILP."""
from locked_tile_milp import *
import random,sys

def run(C,seconds,seed):
    start=time.monotonic();deadline=start+seconds;A,tiles,types,sinks,npats=construct(C);N,M=A.shape
    rows=[0]*N;cols=[]
    for i in range(M):
        rr=A.indices[A.indptr[i]:A.indptr[i+1]];mask=0
        for r in rr:r=int(r);rows[r]|=1<<i;mask|=1<<r
        cols.append(mask)
    conflicts=[]
    for col in cols:
        c=0;s=col
        while s:b=s&-s;s^=b;c|=rows[b.bit_length()-1]
        conflicts.append(c)
    rng=random.Random(seed);nodes=0;cover_count=0;best=None;solution=None;path=[];timed=False
    # Connectivity tested using exact directed graph for every complete degree cover.
    # Memoize only genuine no-cover states, never states that reached a degree cover.
    failed=set()
    def dfs(R,B):
        nonlocal nodes,cover_count,best,solution,timed
        nodes+=1
        if nodes%1024==0 and time.monotonic()>=deadline:timed=True;return False,False
        if R==0:
            cover_count+=1;sink=next(sinks[i]for i in path if types[i]=='SINK');edges=set(e for i in path if types[i]!='SINK'for e in tiles[i]);ss=occ(edges)
            assert len(ss)==len(set(ss)) and set(ss)==slots(C)-{(sink,0)} and not any(group_residue(edges).values())
            cy=cycles(C,edges)
            if best is None or len(cy)<best['cycles']:best={'cycles':len(cy),'sink':sink,'edges':sorted(edges),'selected_long':next(tiles[i]for i in path if types[i]=='LONG10')}
            if not cy:assert check(C,edges,sink)==[];solution=best;return True,True
            return False,True
        if R in failed:return False,False
        r=R;opts=None;nopts=M+1
        while r:
            b=r&-r;r^=b;choices=B&rows[b.bit_length()-1];k=choices.bit_count()
            if not k:
                if len(failed)<500000:failed.add(R)
                return False,False
            if k<nopts:opts=choices;nopts=k
            if k==1:break
        choices=[]
        while opts:
            b=opts&-opts;opts^=b;i=b.bit_length()-1
            # Try larger tiles first and randomize ties; prefer fewer conflicts per covered slot.
            score=(B&conflicts[i]).bit_count()/cols[i].bit_count()+rng.random()*5
            choices.append((score,i))
        choices.sort();anycover=False
        for _,i in choices:
            path.append(i);ok,covered=dfs(R^cols[i],B&~conflicts[i]);path.pop();anycover|=covered
            if ok:return True,True
            if timed:return False,anycover
        if not anycover and len(failed)<500000:failed.add(R)
        return False,anycover
    dfs((1<<N)-1,(1<<M)-1)
    out={'C':C,'seed':seed,'scope':'exactly one ten-edge motif, neutral HH groups of size3/4, one outgoing sink','columns':M,'rows':N,'nodes':nodes,'degree_covers':cover_count,'memoized_no_cover_states':len(failed),'status':'VERIFIED_CAP' if solution else 'TIMEOUT' if timed else 'COMPLETE_SCOPED_NO_CAP','elapsed_seconds':round(time.monotonic()-start,3),'witness':solution,'best_degree_cover':best}
    return out
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('C',type=int);p.add_argument('--seconds',type=float,default=20);p.add_argument('--seed',type=int,default=901);a=p.parse_args();r=run(a.C,a.seconds,a.seed);print(json.dumps(r,separators=(',',':')),flush=True);Path(__file__).with_name(f'exact-{a.C}-{a.seed}.json').write_text(json.dumps(r,separators=(',',':'))+'\n')
