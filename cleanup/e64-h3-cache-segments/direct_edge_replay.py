"""Numerical mirror of ChordJump.lean, including explicit route validation.
Direct packed edge lookup is compared with explicit enumerated neighbor rows. Compare every
query with the original certificate's endpoint sweep. This is not Lean checking.
"""
from pathlib import Path
from hashlib import sha256
from collections import Counter
import sys,json,time
src=Path(sys.argv[1]); replay=Path(__file__).with_name('replay.py')
assert sha256(src.read_bytes()).hexdigest()=='650ecd83f0998d553dd55e851955b0e270a394711f6bf166b02dd85669aa3ab8'
assert sha256(replay.read_bytes()).hexdigest()=='587c14102f968b25cb9cf51847c277c5894676b064d20ff425083370f946ebb4'
s=replay.read_text().replace('944677081cafb6f018a721350077fc05dde9f57ac9c85505421d32467629820a',sha256(src.read_bytes()).hexdigest()).split('t0=time.perf_counter();root=')[0]
args=sys.argv;sys.argv=[str(replay),str(src)];E={};exec(compile(s,str(replay),'exec'),E);sys.argv=args
orig=E['endpoint_sweep'];indices=E['indices'];cnt=Counter();N=21

def run(a,b):return tuple(range(a+1,b+1)) if a<=b else tuple(range(a-1,b-1,-1))
def mask(a,b):return ((1<<(max(a,b)+1))-(1<<min(a,b)))^(1<<a)
def available(v,used,budget):
    left=used&((1<<v)-1);right=used-(used&((1<<(v+1))-1))
    lo=max(left.bit_length(),v-budget,0)
    hi=min((right&((1<<N)-right)).bit_length()-2 if right else N-1,N-1,v+budget)
    assert lo<=v<=hi
    return (1<<(hi+1))-(1<<lo)

def checked(rows,start,active):
    expected=orig(rows,start,active);initial=active
    packed=sum(row<<(22*u) for u,row in enumerate(rows))
    explicit=tuple(tuple(v for v in range(N) if row>>v&1) for row in rows)
    def direct(u,v):return u<N and v<N and bool((packed>>(22*u+v))&1)
    for u in range(N):
        for v in range(N):
            assert direct(u,v)==(v in explicit[u])
            cnt['row_domain_checks']+=1
    chords=tuple(sum(1<<b for b in indices(row) if b<N and abs(a-b)>1) for a,row in enumerate(rows))
    sources=sum(1<<a for a,row in enumerate(chords) if row)
    def jump(v,used,k,tail,fuel):
        nonlocal active
        cnt['jump_calls']+=1
        if active:
            avail=available(v,used,15-k)
            for length in (3,7,15):
                if k>length:continue
                r=length-k
                targets=[v] if not r else ([v-r] if r<=v else [])+[v+r]
                for t in targets:
                    if avail>>t&1 and active>>t&1:
                        path=tail+run(v,t);cnt['witness_checks']+=1
                        seen=1<<start;u=start;good=len(path) in (3,7,15)
                        for w in path:
                            edge=direct(u,w);assert edge==(w in explicit[u])
                            cnt['direct_edge_tests']+=1
                            cnt['explicit_membership_comparisons']+=explicit[u].index(w)+1 if edge else len(explicit[u])
                            good=good and not(seen>>w&1) and edge
                            seen|=1<<w;u=w;cnt['route_edges_checked']+=1
                        good=good and u==t
                        if good:active^=1<<t
                        else:cnt['rejected_witnesses']+=1
        if not fuel or active&used==active or k==15:return
        avail=available(v,used,14-k)
        for a in indices(sources&avail):
            cnt['source_tests']+=1
            occupied=used|mask(v,a)
            for b in indices(chords[a]^(chords[a]&occupied)):
                if active:jump(b,occupied|(1<<b),k+abs(a-v)+1,tail+run(v,a)+(b,),fuel-1)
    jump(start,1<<start,0,(),15)
    cnt['queries']+=1;cnt['removed']+=(initial^active).bit_count()
    assert active==expected,(rows,start,initial,active,expected)
    return active
E['endpoint_sweep']=checked;t0=time.perf_counter();root=tuple(((1<<(i-1)) if i else 0)|((1<<(i+1)) if i+1<N else 0) for i in range(N));last=E['visit'](root,0,0,1)
assert E['stats']['nodes']==37540 and last==497447
print(json.dumps({'scope':'Numerical mirror of direct-edge witness sweep; not a Lean verdict','source_sha256':sha256(src.read_bytes()).hexdigest(),'states':E['stats']['nodes'],'final_offset':last,'baseline_dfs_calls':E['stats']['dfs_calls'],'checked_jump':dict(cnt),'elapsed_seconds':round(time.perf_counter()-t0,3),'exit_status':0},indent=2))
