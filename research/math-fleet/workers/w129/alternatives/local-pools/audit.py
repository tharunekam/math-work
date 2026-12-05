"""Replay H4 local matrix search directly from the numeric Lean source."""
import argparse
from bisect import bisect_left
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from time import monotonic

ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'split'))
sys.path.insert(0,str(ROOT/'lean'))
from audit_ready import decode
from propagation import prepare


def as_ids(width,low,high):
    result=[]
    rank=0
    for i in range(high.bit_length()):
        if high>>i & 1:
            result.append(((i-rank)<<width) | ((low>>(width*rank))% (1<<width)))
            rank+=1
    assert len(set(result))==len(result) and result==sorted(result)
    return result


def find_hints(rows,ids,occur,base,idx):
    live=(1<<bisect_left(ids,idx))-1
    counts=base[:]
    false=0
    def addFalse(x):
        nonlocal false,live
        if false>>x & 1:return
        false|=1<<x
        live &= ~occur[x^1]
        borrow=live & occur[x]
        for k,old in enumerate(counts):
            counts[k] ^= borrow
            borrow &= ~old
    for v in rows[idx]:addFalse(v)
    chain=[]
    while len(chain)<len(occur):
        available=live
        for c in counts[1:]:available &= ~c
        conflict=available & ~counts[0]
        if conflict:
            chain.append(ids[conflict.bit_length()-1])
            return chain
        assert available
        j=ids[available.bit_length()-1]
        candidates=[l for l in rows[j] if not false>>l & 1]
        assert len(candidates)==1 and j<idx
        addFalse(candidates[0]^1)
        chain.append(j)
    raise RuntimeError(('search bound',idx))


def audit(file,cnf,checker):
    start=monotonic()
    src=file.read_text();rows=decode(src,'lit')
    physical=[int(x,0) for x in re.search(r'^def physical : Array Nat := #\[(.+)\]$',src,re.M)[1].split(',')]
    canon={256*a+16*b+c:i for i,(a,b,c) in enumerate(combinations(range(16),3),1)}
    for t in range(1,5):
        for a,b in combinations(range(16),2):canon[4096+256*t+16*a+b]=1+len(canon)
    orig=cnf.read_text().splitlines()
    assert orig[0]=='p cnf 1040 35751' and len(orig)==35752
    originals={tuple(map(int,s.split()[:-1])):i for i,s in enumerate(orig[1:],1)}
    formal=[tuple(canon[physical[v//2]]*(1 if v%2 else -1) for v in row) for row in rows]
    first,size=map(int,re.search(r'localDB.getD \(\(i - (\d+)\) / (\d+)\)',src).groups())
    box=src.split('def poolCodes : Array (Nat × Nat × Nat) := #[',1)[1].split(']',1)[0]
    pools=[as_ids(int(w),int(lo,16),int(hi,16)) for w,lo,hi in re.findall(r'\((\d+),(0x[0-9a-f]+),(0x[0-9a-f]+)\)',box)]
    assert len(pools)==(len(rows)-first+size-1)//size
    assert max(map(len,pools))<=int(re.search(r'growPool (\d+) w low high #\[\]',src)[1])
    assert len(rows)<2**16 and not rows[-1]
    ordered=[int(x) for x,y in re.findall(r'\(localIds(\d+),localMatrix(\d+)\)',src.split('def localDB :',1)[1].split(']',1)[0]) if x==y]
    assert ordered==list(range(len(pools)))
    nums=[originals[x] for x in formal[:first]]+list(range(35752,35752+len(rows)-first))
    total=0; largest=0
    with tempfile.TemporaryDirectory(dir=file.parent) as tmp:
        trace=Path(tmp)/'proof.lrat'
        with trace.open('w') as f:
            for bi,ids in enumerate(pools):
                assert all(v<min(len(rows),first+(bi+1)*size) for v in ids)
                occ,counts=prepare([rows[i] for i in ids],2*len(physical))
                for idx in range(first+bi*size,min(len(rows),first+(bi+1)*size)):
                    h=find_hints(rows,ids,occ,counts,idx)
                    total+=len(h);largest=max(largest,len(h))
                    print(nums[idx],*formal[idx],0,*(nums[j] for j in h),0,file=f)
        p=subprocess.run([str(checker.resolve()),str(cnf.resolve()),str(trace.resolve())],capture_output=True,text=True,check=True)
        assert 'VERIFIED' in p.stdout
        return {'source_sha256':sha256(file.read_bytes()).hexdigest(),'bytes':file.stat().st_size,
                'cnf_sha256':sha256(cnf.read_bytes()).hexdigest(),'trace_sha256':sha256(trace.read_bytes()).hexdigest(),
                'groups':len(pools),'mean_pool_size':sum(map(len,pools))/len(pools),
                'max_pool_size':max(map(len,pools)),'learned_rows':len(rows)-first,'actual_hint_references':total,
                'largest_hint_chain':largest,'wall_seconds':round(monotonic()-start,3),
                'c_checker_stdout':p.stdout,'c_checker_exit':p.returncode,'lean_checked':False}

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for k in ['source','cnf','checker','receipt']:p.add_argument(k,type=Path)
    a=p.parse_args();out=audit(a.source,a.cnf,a.checker)
    a.receipt.write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out))
