"""Check each frontier inclusion by exhaustive local five-choice row induction."""
from functools import lru_cache
import base64
import hashlib
import json
from pathlib import Path
import sys
import time
import zlib
from certify_caps import windows

class Input:
    def __init__(self,b): self.b=b;self.i=0
    def byte(self):
        assert self.i<len(self.b);x=self.b[self.i];self.i+=1;return x
    def nat(self):
        z=0;s=0
        while s<=56:
            x=self.byte();z+=(x&127)<<s
            if x<128:return z
            s+=7
        raise ValueError("bad varint")
    def end(self):assert self.i==len(self.b)

def parse_inclusions(node_data,step_data):
    stream=Input(node_data);n=stream.nat()
    nodes=[None,None];levels=[0,0];canonical={}
    for _ in range(n):
        positive=stream.byte();assert 0<positive<16
        row=tuple(stream.nat() if positive>>k&1 else 0 for k in range(4))
        assert all(c<len(nodes) for c in row)
        child_levels={levels[c] for c in row if c};assert len(child_levels)==1
        h=1+child_levels.pop(); key=(h,row);assert key not in canonical
        canonical[key]=len(nodes);nodes.append(row);levels.append(h)
    stream.end()
    blank=[1]
    for h in range(1,19):blank.append(canonical[(h,(blank[-1],0,0,0))])
    # Rebuild tile row masks independently from the registered V footprint.
    choices=[(0,0,0)]
    for a in (0,2):
        for b in (0,2):
            choices.append(tuple(sum(1<<j for j in range(3) if i==a or j==b) for i in range(3)))
    @lru_cache(None)
    def moves(carry,allowed,required,pair):
        low,high=carry%8,carry//8;u,v=pair&1,pair>>1
        admissible=[]
        for a,b,c in choices if allowed else choices[:1]:
            if low&a or high&b:continue
            group=low|a
            x,y,z=group&1,(group>>1)&1,group>>2
            if u&x or v&y or (required<2 and (u|x)!=required):continue
            admissible.append((2*z+(v|y),8*c+(high|b)))
        return tuple(admissible)
    @lru_cache(None)
    def included(src,dst,carry,req,tail):
        if src==0:return True
        if src==1:return carry!=0 or dst==1
        h=levels[src];assert dst==0 or levels[dst]==h
        inside=h>2;target=(req&1) if inside else 2
        for pair,child in enumerate(nodes[src]):
            if not child:continue
            # This deliberately does not use the generator's nine-state DFA.
            for out_digit,newcarry in moves(carry,inside and not tail,target,pair):
                hit=nodes[dst][out_digit] if dst else 0
                if not included(child,hit,newcarry,req>>1,tail):return False
        return True
    f=Input(step_data);count=f.nat();table={}
    for _ in range(count):
        a=f.nat();z=f.nat();b=f.nat();target,tail=divmod(z,2)
        assert a<len(nodes) and b<len(nodes)
        assert a>1 and levels[a]>=3 and target < 1<<(levels[a]-2)
        assert b==0 or levels[b]==levels[a]
        assert (a,target,tail) not in table
        assert included(a,b,0,target,bool(tail))
        table[a,target,tail]=b
    f.end()
    stats=dict(checked_nodes=n,checked_inclusions=count,recursion_keys=included.cache_info().currsize,
               local_move_signatures=moves.cache_info().currsize)
    return nodes,levels,blank,table,stats

def verify(node_data,step_data,archive,f4,f5):
    nodes,levels,blank,table,stats=parse_inclusions(node_data,step_data)
    accepted=[]
    for holeset,k in ((f4,'four'),(f5,'five')):
        plan=zlib.decompress(base64.b64decode(archive[k+'_first_rejected']))
        assert len(plan)==len(holeset)
        for i,holes in enumerate(holeset):
            expected=plan[i];h=min(expected,16)
            assert 1<=h<=16
            cols=[(1<<h)-1]*33
            for r,c in holes:
                if r<h:cols[c]&=~(1<<r)
            current=blank[h+2]
            for j,target in enumerate(cols):
                current=table[current,target,int(j>=31)]
                if current==0:break
            if expected<=16:assert current==0
            else:
                assert current==blank[h+2]
                accepted.append([k,i])
    return dict(**stats,positive_survivors=accepted)
def main():
    archive,old,lift,out=map(Path,sys.argv[1:]);a=json.loads(archive.read_bytes());f4,f5=windows([old,lift])
    t=time.monotonic();r=verify((out/'row-mdd-registered-nodes.bin').read_bytes(),
                  (out/'row-mdd-registered-steps.bin').read_bytes(),a,f4,f5)
    r['wall_seconds']=time.monotonic()-t;(out/'row-mdd-inclusions.json').write_text(json.dumps(r,indent=2)+'\n')
    print(json.dumps(r))
if __name__=='__main__':main()
