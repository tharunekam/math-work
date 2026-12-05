"""Check every excluded signed D1297 vector model and every completely eliminated second sum."""
from argparse import ArgumentParser
from array import array
from base64 import b64decode
from functools import lru_cache
from importlib.util import spec_from_file_location,module_from_spec
from itertools import combinations,product
from pathlib import Path
from zlib import decompress
import json
import sys
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
spec=spec_from_file_location('cross',HERE/'verify-cross-plane-native.py')
g=module_from_spec(spec);spec.loader.exec_module(g)
N=g.N
check,read,digest,add,sub,neg,axis,bit=g.check,g.read,g.digest,g.add,g.sub,g.NEG,g.axis,g.bit

def main():
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('prepared',type=Path,help='Output of prepare-conditional-triple-input.mjs')
    ap.add_argument('run',type=Path,help='621728 input from verify-cross-plane-native.py --prepare')
    a=ap.parse_args();o=read(HERE/'vector-1297-conditional-cosets.json')
    raw=(a.prepared/'after-labels.bin').read_bytes();check(digest(raw)=='00b88de0cbf2052a95c7a27a8dd6d6636ca6ba6aebcb23132cfa09f2e78a1981','classes')
    K=array('I');K.frombytes(raw)
    if sys.byteorder!='little':K.byteswap()
    del raw
    st=(a.run/'prior-flags.bin').read_bytes();check(digest(st)=='496d99f5418d5403a422295584c8b8164442f50ecee5d7070c63a1d316b7aac2','positive class premises')
    m=bytearray((a.run/'signed.bin').read_bytes());check(digest(m)=='b99a706464f5ed7eb880f2e1e2bca9b4fd28338b21210d8652f00d1c56c553b7','621728 mask')
    newer=read(HERE/'vector-1297-cross-plane-closures.json');D={1:0,2:0};cat=read(HERE/'direct-census.json')['sample_record']
    for tri in cat['specification']:
        v=[3*int(''.join(map(str,cat['rows'][j])),3)+(cat['phases'][j]+(i==2))%3 for i,j in enumerate(tri)]
        s=add(v[0],add(*v[1:]))
        for x,y in combinations(v,2):
            for d in (sub(x,y),sub(y,x)):check(D.setdefault(d,s)==s,'native geometry')
    def rep(d):return min(d,neg[d])
    @lru_cache(None)
    def arms(d,t):return tuple(sorted({d,rep(add(d,t)),rep(sub(d,t))}))
    for d,t in newer['independent_native_27']:
        for x in arms(d,t):g.setbit(m,N*x+t)
    for doc in (read(HERE/'cross-plane-native-obstructions.json'),newer):
        delta=decompress(b64decode(doc['bitmask_zlib_base64'],validate=True))
        check(len(delta)==len(m) and digest(delta)==doc['bitmask_sha256'],'mask increment')
        m=bytearray(x|y for x,y in zip(m,delta))
    check(digest(m)==o['aggregate_sha256']=='938b7e2e487262c496341b3db827792b06f2451bf4bfe479db3022ae1d1be177','preprojection baseline')
    matdoc=read(HERE/'vector-1297-hole-projection.json');matrix=decompress(b64decode(matdoc['data']))
    check(digest(matrix)=='2efd594589ca211aac2a45aedfbac8cb580520e91924cff21cc7a14950088b6d','signed cycle matrix')
    positive=0;witnesses={}
    for t,block in o['witness_blocks']:
        A=arms(1297,t);T=D.copy()
        for d in A:T[d]=T[neg[d]]=t
        for j,(cause,steps) in enumerate(block):
            derived=set()
            def cls(f,x):
                check(0<=f<3481 and f!=2 and 0<=x<N,'allowed coordinates');return K[N*f+x]
            def yes(f,x):
                ku=cls(f,x);return st[ku]==1 or ku in derived
            for f,x,y,z in steps:
                check(len({x,y,z})==3 and yes(f,x) and yes(f,y),'conditional positive premises')
                check(T.get(sub(x,y))==add(z,add(x,y)),'positive signed join')
                kz=cls(f,z);check(st[kz]==0 and kz not in derived,'fresh positive consequence')
                derived.add(kz);positive+=1
            h,d,s,f,x,y,z=cause
            check(len({x,y,z})==3 and all(yes(f,p) for p in (x,y,z)),'three conditional incidences')
            check(s==add(x,add(y,z)) and d in {axis(v,w) for v,w in combinations((x,y,z),2)},'required value')
            witnesses[t,j]=h,d,s,f,x,y,z
    @lru_cache(None)
    def space(t,u):
        W={add(x,y) for x,y in product((0,1297,neg[1297]),(0,t,neg[t]))}
        H={add(w,z) for w,z in product(W,(0,u,neg[u]))};check(len(H)==27,'host dimension')
        return H,min(rep(add(u,w)) for w in W)
    @lru_cache(None)
    def model(t,u,k):
        check((matrix[t*N+u]>>k)&1,'model outside prior cyclic matrix')
        A=arms(1297,t);v=A[k//2]
        if k%2:v=neg[v]
        H,_=space(t,u);table={rep(x):0 for x in H if x}
        for L,s in ((A,t),(arms(rep(t),u),u),(arms(rep(u),v),v)):
            for d in L:check(table[d]==0,'long arms disjoint');table[d]=s
        check(len(table)==13,'host directions');return table
    excluded=set();pairs=set()
    for t,rows,empties in o['excluded_models']:
        for u,k,i in rows:
            key=t,u,k;check(key not in excluded,'duplicate');table=model(t,u,k)
            check(not any(bit(m,N*d+s) for d,s in table.items()),'not fresh')
            h,d,s,f,x,y,z=witnesses[t,i]
            H,q=space(t,u);check(q==h and sub(y,x) in H and sub(z,x) in H,'single physical coset')
            check(table[d]!=s,'candidate signed table violates required line');excluded.add(key)
        for u in empties:
            check((t,u) not in pairs and any((t,u,k) in excluded for k in range(6)),'nonempty earlier pair')
            for k in range(6):
                if matrix[t*N+u]&(1<<k):
                    table=model(t,u,k)
                    if not any(bit(m,N*d+s) for d,s in table.items()):check((t,u,k) in excluded,'surviving third option')
            pairs.add((t,u))
    check(len(excluded)==o['certified_model_exclusions'] and len(pairs)==o['certified_second_sum_exclusions'],'terminal counts')
    print(json.dumps({'verified_conditional_coset_witnesses':len(witnesses),'positive_native_joins':positive,
                      'fresh_forbidden_signed_models':len(excluded),'completely_excluded_ordered_pairs':len(pairs)}))
if __name__=='__main__':main()
