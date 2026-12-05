"""Verify each D(1297) exclusion in the original ternary coordinates of sample 323."""
from argparse import ArgumentParser
from array import array
from base64 import b64decode
from importlib.util import module_from_spec,spec_from_file_location
from itertools import combinations
from pathlib import Path
from zlib import decompress
import json
import sys
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
spec=spec_from_file_location('cross_plane',HERE/'verify-cross-plane-native.py')
geo=module_from_spec(spec);spec.loader.exec_module(geo)
N=geo.N
add,sub,neg,axis,bit,setbit,check,read,digest=geo.add,geo.sub,geo.NEG,geo.axis,geo.bit,geo.setbit,geo.check,geo.read,geo.digest

def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('prepared',type=Path,help='Output directory of prepare-conditional-triple-input.mjs')
    p.add_argument('run',type=Path,help='621728 input written by verify-cross-plane-native.py --prepare')
    a=p.parse_args()
    result=read(HERE/'vector-1297-cross-plane-closures.json')
    raw=(a.prepared/'after-labels.bin').read_bytes()
    check(digest(raw)=='00b88de0cbf2052a95c7a27a8dd6d6636ca6ba6aebcb23132cfa09f2e78a1981','physical classes')
    K=array('I');K.frombytes(raw)
    if sys.byteorder!='little':K.byteswap()
    del raw
    state=bytearray((a.run/'prior-flags.bin').read_bytes());check(digest(state)=='496d99f5418d5403a422295584c8b8164442f50ecee5d7070c63a1d316b7aac2','prior flags')
    mask=bytearray((a.run/'signed.bin').read_bytes())
    check(digest(mask)=='b99a706464f5ed7eb880f2e1e2bca9b4fd28338b21210d8652f00d1c56c553b7','earlier signed mask')
    cross=read(HERE/'cross-plane-native-obstructions.json')
    for c,*_ in cross['native_implication_obstructions']:
        check(not state[c] and K[c]==c,'new exterior class');state[c]=2
    delta=decompress(b64decode(cross['bitmask_zlib_base64'],validate=True))
    check(len(mask)==len(delta) and digest(delta)==cross['bitmask_sha256'],'prior delta')
    mask=bytearray(v|w for v,w in zip(mask,delta));check(digest(mask)==result['baseline_623075_sha256']=='68b50bb1393c03eb4a175cde2aff3b7c996ed1daa347b4b83a8892ff280e2d68','prior 623075 cells')
    D={1:0,2:0};cat=read(HERE/'direct-census.json')['sample_record']
    for tri in cat['specification']:
        points=[3*int(''.join(map(str,cat['rows'][j])),3)+(cat['phases'][j]+(i==2))%3 for i,j in enumerate(tri)]
        t=add(points[0],add(*points[1:]))
        for x,y in combinations(points,2):
            for d in (sub(x,y),sub(y,x)):check(D.setdefault(d,t)==t,'native triple')
    nonshort=set(read(HERE/'nonvector-forbidden-sums.json')['nonshort_inputs_including_native_arms'])|{443,326,1058,484,52}
    for d in range(1,N):
        if bit(mask,N*d):nonshort.add(d)
    for d,t in D.items():
        if t:nonshort.update((min(d,neg[d]),min(t,neg[t])))
    def arms(d,t):
        return {d,min(add(d,t),neg[add(d,t)]),min(sub(d,t),neg[sub(d,t)])}
    native=bytearray(len(mask))
    for d,t in result['independent_native_27']:
        for r in arms(d,t):
            i=r*N+t;check(not bit(mask,i) and not bit(native,i),'27-cell crosswalk');setbit(native,i)
    check(digest(native)==result['native_exclusive_27_sha256'],'independent native delta')
    mask=bytearray(v|w for v,w in zip(mask,native))
    check(digest(mask)==result['merged_prior_sha256']=='8861d8e6fc9e833ede53a164b41aeefc16a8a472fc840542e05001a1b4ed74a3','623102 baseline')
    out=bytearray(len(mask));rejected=set();steps=0
    for row in result['conditional_obstructions']:
        t=row['t'];check(t not in rejected and t>0,'distinct signed hypothesis')
        A=arms(1297,t);check(len(A)==3 and min(t,neg[t]) not in A,'physical long orbit')
        table=D.copy()
        for v in A:
            for d in (v,neg[v]):check(table.setdefault(d,t)==t,'compatible conditional join')
        activated=set()
        def cls(f,x):
            check(isinstance(f,int) and 0<=f<3481 and f!=2 and 0<=x<N,'source position')
            return K[f*N+x]
        def live(f,x):
            c=cls(f,x);return state[c]==1 or c in activated
        def join(f,x,y,z):
            check(len({x,y,z})==3 and live(f,x) and live(f,y),'two available points')
            check(table.get(sub(x,y))==add(z,add(x,y)),'physical Steiner join')
            return cls(f,z)
        for f,x,y,z in row['steps']:
            c=join(f,x,y,z);check(not state[c] and c not in activated,'fresh consequence');activated.add(c);steps+=1
        kind,f,*w=row['ending']
        if kind==1:
            check(state[join(f,*w)]==2,'signed closure reaches exterior')
        elif kind==2:
            x,y,z=w
            check(len(set(w))==len(w)==3 and all(live(f,p) for p in w) and add(z,add(x,y))==0,'physical affine triple')
            r=axis(x,y);check(r in nonshort or r in A or r==min(t,neg[t]),'nonshort direction')
        else:
            check(kind==3 and len(w)==len(set(w))==28 and all(live(f,p) for p in w),'plane exceeds capacity')
        rejected.add(t)
        for d in A:
            i=d*N+t;check(not bit(mask,i) and not bit(out,i),'fresh complete orbit');setbit(out,i)
    selected=result['tested_nonzero_sums'];check(selected==sorted(set(selected)) and rejected<=set(selected),'domain')
    check([t for t in selected if t not in rejected]==result['retained_sums'],'remaining labels')
    check(out==decompress(b64decode(result['bitmask_zlib_base64'],validate=True)) and digest(out)==result['bitmask_sha256'],'120 new cells')
    combined=bytes(v|w for v,w in zip(mask,out));cells=sum(x.bit_count() for x in combined)
    check(digest(combined)==result['combined_sha256'] and cells==result['combined_signed_cells'],'signed result')
    print(json.dumps({'excluded_D1297_sums':len(rejected),'explicit_joins':steps,'remaining_screened_sums':len(selected)-len(rejected),'combined_cells':cells,'sha256':digest(combined)}))
if __name__=='__main__':main()
