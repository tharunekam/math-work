"""Resumable exact search at leading output coefficient 400; all terminals derived by range."""
import argparse
import hashlib
import json
from bisect import bisect_right,insort
from collections import Counter
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from subprocess import check_output
from quintic_frontier import high_rows,exclusion,cutoff,upper_rational_root
from inverse_cubic import read_signed
from inverse_high import reverse_jumps

here=Path(__file__).resolve().parent
source_paths=[Path(__file__),here/'quintic_terminals.cpp',here/'quintic_frontier.py',
              here.parent/'pell/inverse_cubic.py',here.parent/'pell/inverse_high.py',here.parent/'pell/inverse_output.py']
source_hashes={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in source_paths}
ledger=here/'quintic-400-progress.json'
cache=here/'quintic-terminal-cache.json'

def save(path,data):
    temp=path.with_suffix('.part');temp.write_text(json.dumps(data,indent=2)+'\n');temp.replace(path)

class Terminals:
    def __init__(self):
        self.fingerprint=source_hashes['quintic_terminals.cpp']
        z=json.loads(cache.read_text()) if cache.exists() else None
        if not z or z['source_sha256']!=self.fingerprint:z={'r0_done':0,'rows':[]}
        self.done=z['r0_done'];self.rows=sorted(tuple(t) for t in z['rows'])

    def through(self,maxs):
        needed=isqrt(9+40*maxs*(maxs+1))
        if needed>self.done:
            upto=max(needed,min(2*self.done,needed+500000))
            if upto>900000000:raise RuntimeError('terminal C++ certified integer limit exceeded')
            out=check_output([str(here/'.quintic-terminals'),str(self.done+1),str(upto)],text=True)
            for line in out.splitlines():insort(self.rows,tuple(map(int,line.split())))
            self.done=upto
            save(cache,dict(source_sha256=self.fingerprint,r0_done=self.done,rows=self.rows))
        return self.rows[:bisect_right(self.rows,(maxs+1,))]


def solve(z,state,terms,count):
    s4=400;r5,r3,upper7,top=state;a,b=abs(r5),abs(r3);hits=[]
    for upper6,e7 in reverse_jumps(10*s4*z,upper7):
        r2,rem=divmod(-4*e7,r5)
        if rem or r2%40:continue
        count['group_7']+=1
        K=F(19,40)*(r2*r2+F(40*b*z*z,a)+F(b**3,a));L=F(38*b*s4,a)
        vmax=int((L+upper_rational_root(L*L+4*K))/2)
        for s2 in range(-(vmax//10)*10,vmax+1,10):
            B6=5*(z*z+2*s4*s2)
            if B6<0:continue
            for upper5,e6 in reverse_jumps(B6,upper6):
                r1,rem=divmod(-8*e6-r3*r3,2*r5)
                if rem or r1%40:continue
                count['group_6']+=1
                for lower4 in range(10):
                    B4,upper4=read_signed(-(r2*r2+2*r1*r3)//8,lower4)
                    if B4%5:continue
                    W=B4//5-s2*s2
                    if W<s4:continue
                    if not z and W%(2*s4)!=s4:continue
                    for s0,r0,d0,a0 in terms.through((W-s4)//(2*s4)):
                        rest=W-(2*s0+1)*s4
                        if z:
                            s1,rem=divmod(rest,2*z)
                            if rem or s1%2:continue
                        elif rest:continue
                        else:
                            BB,d=read_signed(-(r0*r5+r2*r3)//4,upper4)
                            s1,rem=divmod(BB,10*s4)
                            if rem or s1%2 or d!=upper5:continue
                        count['terminal_central']+=1
                        B5,d=read_signed(-(r0*r5+r2*r3)//4,upper4)
                        if d!=upper5 or B5!=10*(s4*s1+z*s2):continue
                        count['central_exact']+=1
                        d=d0
                        lower=((-r0*r1//4,5*(2*s0+1)*s1),
                               (-(r1*r1+2*r0*r2)//8,5*(s1*s1+(2*s0+1)*s2)),
                               (-(r0*r3+r1*r2)//4,5*((2*s0+1)*z+2*s1*s2)))
                        for e,expect in lower:
                            BB,d=read_signed(e,d)
                            if BB!=expect:break
                        else:
                            if d!=lower4:continue
                            sg=1 if r5>0 else -1
                            p=[(sg*r0-3)//2,sg*r1//2,sg*r2//2,sg*r3//2,0,sg*r5//2]
                            assert sum(p)%3==0
                            hits.append(dict(P=p,S=[s0,s1,s2,z,s4],units=a0,top=top))
    return hits


def main(end):
    states=[h for h in high_rows(400) if not exclusion(400,*h[:2])]
    if ledger.exists():
        data=json.loads(ledger.read_text());assert data['source_sha256']==source_hashes
    else:
        data=dict(s4=400,admissible_s3_step=10,source_sha256=source_hashes,
                  incomplete_scope=True,rows=[dict(state=h,s3_strict_upper_bound=cutoff(400,*h[:2]),
                                                   last_fully_completed_s3=-10,counters={},candidates=[]) for h in states])
    terms=Terminals();save(ledger,data)
    for z in range(0,end+1,10):
        for row in data['rows']:
            if z<=row['last_fully_completed_s3'] or z>=row['s3_strict_upper_bound']:continue
            count=Counter();found=solve(z,row['state'],terms,count)
            for key,value in count.items():row['counters'][key]=row['counters'].get(key,0)+value
            row['candidates'].extend(found);row['last_fully_completed_s3']=z
            data['incomplete_scope']=any(r['last_fully_completed_s3']+10<r['s3_strict_upper_bound'] for r in data['rows'])
            save(ledger,data)
            if found:print(json.dumps(found),flush=True);return
        if z%100==0:print('completed up to',z,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('end',type=int);main(p.parse_args().end)
