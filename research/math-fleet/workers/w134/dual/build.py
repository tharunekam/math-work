"""Use stored LRAT for expensive rows and global incidence recovery everywhere else."""
from argparse import ArgumentParser
from pathlib import Path
from hashlib import sha256
import json,re,sys
root=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(Path(__file__).resolve().parents[1]/'cert'),str(root)]
from emit_signotope import read_proof,table,array

PATCH='''def directFind (needle : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | n+1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi) / 2
      if directKey.getD mid 0 < needle then directFind needle n (mid+1) hi
      else directFind needle n lo mid
    else lo
def hints (i : Nat) : List Nat :=
  let k := directFind i FUEL 0 directKey.size
  if k < directKey.size && directKey.getD k 0 == i then directList k else fallbackHints i
'''


def direct_table(rows):
    choices=[(3,4),(4,5),(5,6),(6,7)]
    out=[]
    for a,b in choices:
        data=table('direct',rows,a,b)
        out.append((len(data),data,a,b))
    return min(out)


def select(vanilla,profile,reasons,initial,cap):
    old='def hints (i : Nat) : List Nat :='
    assert vanilla.count(old)==1
    src=vanilla.replace(old,'def fallbackHints (i : Nat) : List Nat :=')
    before,after=src.split('def rowOK ',1)
    w=max(x for r in reasons for x in r).bit_length()
    candidates=sorted(profile,key=lambda x:(-(x[1]-x[2])/(6+w*x[2]/4),x[0]))
    def render(k):
        ids=sorted(x[0] for x in candidates[:k]);rr=[reasons[i-initial] for i in ids]
        _,t,a,b=direct_table(rr)
        text=before+array('directKey',ids)+t+PATCH.replace('FUEL',str(len(ids).bit_length()+1))+'\ndef rowOK '+after
        return text,ids,a,b
    low=1;hi=len(candidates)
    while low<hi:
        k=(low+hi+1)//2;source,_,_,_=render(k)
        if len(source.encode())<=cap:low=k
        else:hi=k-1
    return render(low)


def parse_array(source,name):
    m=re.search(r'^def '+name+r' : Array Nat := #\[([^\n]*)\]$',source,re.M)
    if not m:raise ValueError(name)
    return [int(x,0) for x in m[1].split(',') if x]


def audit(source,ids,a,b,reasons,bound):
    assert parse_array(source,'directKey')==ids
    rec=[reasons[k-bound] for k in ids];width=max(v for r in rec for v in r).bit_length()
    first=parse_array(source,'directA');second=parse_array(source,'directB');rows=[]
    for j in range((len(ids)+63)//64):rows+=parse_array(source,'direct'+str(j))
    assert len(rows)==len(ids)
    for j,(encoded,orig) in enumerate(zip(rows,rec)):
        xs=[];x=encoded
        while x>1:
            if x%2==0:
                key=(x>>1)%2**a;x>>=a+1
                xs.append((first[j//256]>>(width*key))%2**width)
            elif x%4==1:
                key=(x>>2)%2**b;x>>=b+2
                xs.append((second[j//256]>>(width*key))%2**width)
            else:
                xs.append((x>>2)%2**width);x>>=width+2
        assert x==1 and xs==orig
    # Check the exact bounded binary search at every possible query.
    members = set(ids)
    for i in range(bound,bound+len(reasons)):
        l,h=0,len(ids)
        for _ in range(len(ids).bit_length()+1):
            if l<h:
                m=(l+h)//2
                if ids[m]<i:l=m+1
                else:h=m
        assert (l<len(ids) and ids[l]==i)==(i in members)
    return len(rows)


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    for key in ['vanilla','profile','cnf','trace','output','receipt']:p.add_argument(key,type=Path)
    p.add_argument('--cap',type=int,default=523500);a=p.parse_args()
    vs,db,rs,b=read_proof(a.cnf,a.trace);prof=json.loads(a.profile.read_text());assert len(prof)==len(rs)
    source,ids,c,d=select(a.vanilla.read_text(),prof,rs,b,a.cap)
    idset=set(ids);audit(source,ids,c,d,rs,b);a.output.write_text(source)
    base=sum(y for _,y,_ in prof);stored=sum(z for x,_,z in prof if x in idset)
    recovery=sum(y for x,y,_ in prof if x not in idset);total=stored+recovery
    data={'candidate_sha256':sha256(a.output.read_bytes()).hexdigest(),'source_bytes':a.output.stat().st_size,'previous_bytes':a.vanilla.stat().st_size,'registered_rows':len(ids),'all_learned_rows':len(rs),'global_steps_without_patch':base,'global_steps_still_recovered':recovery,'fast_replay_hints':stored,'all_verified_hints':total,'saved_replayed_hints':base-total,'prior_global_steps_eliminated':base-recovery,'source_lrat_sha256':sha256(a.trace.read_bytes()).hexdigest(),'trace_hash_convention':'file bytes including gzip header','every_patched_row_decoded_and_compared':True,'unpatched_search_audited':True,'official_lean_verified':False}
    a.receipt.write_text(json.dumps(data,indent=2)+'\n');print(json.dumps(data))
