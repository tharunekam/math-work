"""Replay the W126 incidence algorithm and compare every row with its LRAT cost."""
from pathlib import Path
from argparse import ArgumentParser
import sys,json
root=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(Path(__file__).resolve().parents[1]/'cert'),str(root)]
from emit_signotope import read_proof

def measured_recovery(data):
    vs,db,rs,bound=data
    occ=[0]*(len(vs)*2+1)
    digits=max(map(len,db)).bit_length()
    levels=[0]*digits
    for i,row in enumerate(db):
        for l in row:occ[l]|=1<<i
        for p in range(digits):
            if len(row)&(1<<p):levels[p]|=1<<i
    profile=[];tests=0;mx=0
    for i in range(bound,len(db)):
        count=list(levels);allow=(1<<i)-1;false=0
        def falsify(l):
            nonlocal allow,false
            if false>>l&1:return
            false |=1<<l
            allow &= ~occ[l^1]
            borrow=occ[l]
            for pos in range(digits):
                c=count[pos];count[pos]^=borrow;borrow&=~c
        for l in db[i]:falsify(l)
        for fuel in range(2*len(vs)+1):
            candidates=allow
            for c in count[1:]:candidates&=~c
            conflicts=candidates & ~count[0]
            if conflicts:
                j=conflicts.bit_length()-1
                assert j<i and all((false>>l)&1 for l in db[j])
                break
            assert candidates>0
            j=candidates.bit_length()-1
            free=[l for l in db[j] if not (false>>l)&1]
            assert j<i and len(free)==1
            falsify(free[0]^1)
        else:raise ValueError(f'ran out of fuel at {i}')
        profile.append([i,fuel+1,len(rs[i-bound])])
        tests+=fuel+1;mx=max(mx,fuel+1)
    print('Python independent recovery',len(rs),'learned clauses',tests,'verified antecedents; max chain',mx,flush=True)
    return profile

if __name__=='__main__':
    ap=ArgumentParser(description=__doc__)
    for x in ['cnf','trace','profile']:ap.add_argument(x,type=Path)
    a=ap.parse_args()
    profile=measured_recovery(read_proof(a.cnf,a.trace))
    a.profile.write_text(json.dumps(profile,separators=(',',':'))+'\n')
