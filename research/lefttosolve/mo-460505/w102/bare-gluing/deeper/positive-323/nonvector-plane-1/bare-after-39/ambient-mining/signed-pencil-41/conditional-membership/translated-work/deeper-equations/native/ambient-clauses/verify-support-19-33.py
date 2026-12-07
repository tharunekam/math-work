"""Verify every two-line deduction and recompute the support-19/33 coverage by row bitsets."""
from collections import defaultdict
from array import array
import hashlib,itertools,json,struct,sys
from pathlib import Path
N=2187
def plus(a,b):return sum(((a//3**i+b//3**i)%3)*3**i for i in range(7))
def neg(a):return plus(a,a)
def axis(a,b):
    d=plus(a,neg(b));return min(d,neg(d))
def key(d,s):
    return min(d,axis(0,plus(d,s)),axis(d,s))*N+s
def main():
    w=Path(sys.argv[1]);cert=json.loads(Path(sys.argv[2]).read_text());prior=json.loads(Path(sys.argv[3]).read_text())
    assert len(prior)==9314 and cert['supports']==[19,33]
    raw=(w/'export.groups').read_bytes();flags=(w/'physical-6118.bin').read_bytes()
    assert hashlib.sha256(raw).hexdigest()=='ddfe403b4d391148c762bff80bbf104763f29bb373b1ca7c0f6cd0f404781a93'
    assert hashlib.sha256(flags).hexdigest()=='6118b3248ead3ff9804931b764cefa738409f2d417ba3339c8508da0816971ea'
    ids=array('I');ids.frombytes(raw)
    if sys.byteorder!='little':ids.byteswap()
    base=bytearray(len(flags))
    for i,f in zip(ids,flags):
        if f:base[i]|=f
    clauses=[]
    for rule in cert['clauses_on_matched_pairs']:
        families=[];c=rule['common_class'];assert base[c]==0
        for polarity,edge in [(1,rule['positive']),(2,rule['negative'])]:
            f,x,y,z,d,s=edge;assert f in cert['fragments'] and flags[f*N+x]==1 and len({x,y,z})==3
            assert axis(x,y)==d and plus(x,plus(y,z))==s
            groups=[ids[f*N+y],ids[f*N+z]];assert groups.count(c)==1
            assert base[next(g for g in groups if g!=c)]==polarity
            families.append(key(d,s))
        k=tuple(sorted(families));assert len(set(k))==2 and list(k)==rule['families']
        assert not any(set(q)<=set(k) for q in prior)
        clauses.append(k)
    assert len(set(clauses))==len(clauses)
    bank=(w/'native.bin').read_bytes();assert hashlib.sha256(bank).hexdigest()=='1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5'
    rows=[[],[]];carriers=defaultdict(int);allfam=set()
    for s,i,*vec in struct.iter_unpack('<BH'+'HH'*13,bank):
        if s not in (19,33):continue
        k=int(s==33);cs=[(a,b) for a,b in zip(vec[::2],vec[1::2])]
        fixed=frozenset(key(a,b) for a,b in cs);m=sum(1<<a for a,b in cs);h=sum(1<<a for a,b in cs if not b)
        if k:
            j=len(rows[1])
            for fam in fixed:carriers[fam]|=1<<j
        allfam.update(fixed);rows[k].append((i,m,h,fixed))
    assert [len(r) for r in rows]==cert['frozen_native_counts']
    old=[tuple(q) for q in prior if set(q)<=allfam]
    full=(1<<len(rows[1]))-1
    def masks(cs,rules):
        rejected=0
        for clause in rules:
            hit=full
            for lit in clause:
                if lit not in cs:
                    hit &= carriers[lit]
                    if not hit:break
            rejected|=hit
        return rejected
    previous=0;additional=0;any_new=0;geometric=0;per=[0]*len(clauses)
    for _,m,h,cs in rows[0]:
        geo=0
        for j,(_,n,k,_) in enumerate(rows[1]):
            sh=m&n
            if not sh or (sh&(sh-1)==0 and sh&h&k):geo|=1<<j
        geometric+=geo.bit_count()
        base_block=masks(cs,old)
        new=0
        for j,q in enumerate(clauses):
            reach=geo&masks(cs,[q]);per[j]+=reach.bit_count();new|=reach
        previous+=(geo&base_block).bit_count()
        additional+=(geo&~base_block&new).bit_count();any_new+=(geo&new).bit_count()
    assert geometric==cert['geometrically_eligible_row_pairs'] and any_new>=cert['pairs_removed_by_binary_clauses']
    assert all(x>=rule['compatible_native_pairs'] for x,rule in zip(per,cert['clauses_on_matched_pairs']))
    out={'scope':'two distinct native marks in bare specimen 323','supports':[19,33],'fragments':cert['fragments'],'canonical_clauses':len(clauses),'other_earlier_clauses':len(prior),'earlier_relevant_to_two_rosters':len(old),'independent_ground_joins':2*len(clauses),'geometrically_eligible_native_pairs':geometric,'pairs_excluded_by_earlier_clauses':previous,'paired_rows_satisfying_new_obstruction':any_new,'additional_previously_viable_pairs_excluded':additional,'pair_count_after_both':geometric-previous-additional,'proof_sha256':hashlib.sha256(Path(sys.argv[2]).read_bytes()).hexdigest(),'verified':True}
    Path(sys.argv[4]).write_text(json.dumps(out,separators=(',',':'))+'\n');print(json.dumps(out),flush=True)
if __name__=='__main__':main()
