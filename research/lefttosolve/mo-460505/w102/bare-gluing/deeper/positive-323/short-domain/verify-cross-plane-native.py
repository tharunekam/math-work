"""Build the pinned 621728-cell snapshot and replay cross-fragment native implications."""
from argparse import ArgumentParser
from array import array
from base64 import b64decode
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from zlib import decompress
import json
import sys

HERE = Path(__file__).resolve().parent
N = 2187

def check(value, message):
    if not value:
        raise ValueError(message)

def read(path):
    return json.loads(path.read_bytes())

def digest(data):
    return sha256(data).hexdigest()

def add(a, b):
    return (a + b) % 3 + 3 * add(a // 3, b // 3) if a or b else 0

NEG = [add(i, i) for i in range(N)]

def sub(a, b):
    return add(a, NEG[b])

def axis(a, b):
    return min(sub(a,b),sub(b,a))

def setbit(bits, i):
    bits[i//8] |= 1 << (i%8)

def bit(bits, i):
    return (bits[i//8] >> (i%8)) & 1

def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('prepared',type=Path,help='Output directory of prepare-conditional-triple-input.mjs')
    p.add_argument('signed_616594',type=Path)
    p.add_argument('--native-159',type=Path,default=HERE.parent/'template-bank/joint-independent/global-cap/native-exclusive-159.json')
    p.add_argument('--prepare',type=Path,help='Write the earlier mask and flags for the C++ discoverer')
    p.add_argument('--certificate',type=Path)
    a=p.parse_args(); mask=bytearray(a.signed_616594.read_bytes())
    check(digest(mask)=='76e192814f7531280ebd228d747f337f0243847c3cb3023fd35cbeaebeb73c8b','prior global mask')
    for path in [HERE/'universal-conditional-all-rows-mask.json',a.native_159,HERE/'post-conditional-short-1056.json']:
        o=read(path);d=decompress(b64decode(o['bitmask_zlib_base64'],validate=True))
        check(len(d)==len(mask) and digest(d)==o['bitmask_sha256'],'corrupt delta')
        mask=bytearray(u|v for u,v in zip(mask,d))
    check(digest(mask)=='b99a706464f5ed7eb880f2e1e2bca9b4fd28338b21210d8652f00d1c56c553b7','expected combined mask')
    raw=(a.prepared/'after-labels.bin').read_bytes()
    check(digest(raw)=='00b88de0cbf2052a95c7a27a8dd6d6636ca6ba6aebcb23132cfa09f2e78a1981','incidence classes')
    k=array('I');k.frombytes(raw)
    if sys.byteorder!='little':k.byteswap()
    state=bytearray((a.prepared/'after-flags.bin').read_bytes())
    check(digest(state)=='07306449b173e5094b01e98bf7044bead3d1d68bb294808ac3188eed0ff7898e','incidence flags')
    for fn,field in [('universal-conditional-all-rows.json','hypothetical_class_separations'),('post-conditional-short-1056.json','conditional_incidence_steps')]:
        for c,*_ in read(HERE/fn)[field]:
            check(k[c]==c and not state[c],'repeated earlier obstruction');state[c]=2
    check(digest(state)=='496d99f5418d5403a422295584c8b8164442f50ecee5d7070c63a1d316b7aac2','prior marked incidences')
    if a.prepare:
        a.prepare.mkdir(exist_ok=True,parents=True)
        (a.prepare/'prior-flags.bin').write_bytes(state);(a.prepare/'signed.bin').write_bytes(mask)
    if not a.certificate:return
    o=read(a.certificate);D={1:0,2:0};cat=read(HERE/'direct-census.json')['sample_record']
    for tri in cat['specification']:
        points=[int(''.join(map(str,cat['rows'][j])),3)*3+(cat['phases'][j]+(i==2))%3 for i,j in enumerate(tri)]
        u=add(points[0],add(*points[1:]))
        for x,y in combinations(points,2):
            for d in [sub(x,y),sub(y,x)]:check(D.setdefault(d,u)==u,'native input')
    nonshort=set(read(HERE/'nonvector-forbidden-sums.json')['nonshort_inputs_including_native_arms'])|{443,326,1058,484,52}
    for d in range(1,N):
        if bit(mask,N*d):nonshort.add(d)
    for d,t in D.items():
        if t:nonshort.update([min(d,NEG[d]),min(t,NEG[t])])
    corpus=decompress(b64decode(read(HERE/'nonvector-fragments.json')['data'],validate=True))
    check(digest(corpus)=='ea7bab72a8f43ea911f2ffe648392198dfa59a5528cb088d2eb1dd6702e10cad','fragments')
    F=[set(r[1]) for r in json.loads(corpus)];forbidden=set()
    for c,kind,n,*r in o['native_implication_obstructions']:
        check(k[c]==c and state[c]==0 and n>=0,'fresh class'); assumed={c}
        def C(f,x):
            check(0<=f<len(F) and f!=2 and 0<=x<N,'unassigned physical coordinates');return k[N*f+x]
        def yes(f,x):
            c=C(f,x);return state[c]==1 or c in assumed
        def join(f,x,y,z):
            check(len({x,y,z})==3 and yes(f,x) and yes(f,y),'native join premises')
            check(D[sub(x,y)]==add(z,add(x,y)),'native third coordinate')
            return C(f,z)
        for j in range(n):
            q=join(*r[4*j:4*j+4]);check(not state[q] and q not in assumed,'new implication');assumed.add(q)
        f,*w=r[4*n:]
        if kind==1:
            check(state[join(f,*w)]==2,'known exterior')
        elif kind==2:
            x,y,z=w
            check(len({x,y,z})==3 and all(yes(f,v) for v in w) and add(x,add(y,z))==0 and axis(x,y) in nonshort,'nonvector affine obstruction')
        else:
            check(kind==3 and len(set(w))==len(w)==28 and all(yes(f,v) for v in w),'27-point capacity')
        state[c]=2;forbidden.add(c)
    delta=bytearray(len(mask));totals=set()
    for d,t,f,x,y,z in o['new_witnesses']:
        check({x,y}<=F[f] and len({x,y,z})==3 and k[N*f+z] in forbidden,'positive projection witnesses')
        check(add(z,add(x,y))==t and (d,t) not in totals,'signed family')
        dirs={axis(u,v) for u,v in combinations((x,y,z),2)}
        check(min(dirs)==d and len(dirs)==(3 if t else 1),'orbit images')
        check(not (t and D.get(min(t,NEG[t]))==0),'prior short')
        for v in dirs:
            i=N*v+t;check(D.get(v,t)==t and not bit(mask,i) and not bit(delta,i) and (t or v not in nonshort),'new signed cell');setbit(delta,i)
        totals.add((d,t))
    combined=bytes(x|y for x,y in zip(mask,delta));cells=sum(x.bit_count() for x in combined)
    check(delta==decompress(b64decode(o['bitmask_zlib_base64'])) and digest(delta)==o['bitmask_sha256'],'delta')
    check(digest(combined)==o['combined_sha256'] and cells==o['combined_signed_cells'],'combined mask')
    check(sum(c in forbidden for c in k)==o['new_exterior_memberships'],'exterior count')
    print(json.dumps({'excluded_classes':len(forbidden),'new_signed_families':len(totals),'combined_signed_cells':cells,'combined_sha256':digest(combined)}))
if __name__=='__main__':main()
