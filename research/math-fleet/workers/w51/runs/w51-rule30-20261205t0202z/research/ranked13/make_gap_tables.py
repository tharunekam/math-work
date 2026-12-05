"""Generate finite minimum-rank certificates for all 101011/white blocks."""
from functools import lru_cache
from pathlib import Path
import json

from check_mixture import CORE, SIZE, STEPS, first_ten, image, bits, scc

# Modes 0,1,2,3,4 = ordinary, A, B, C, D.
EX = {1:1, 59:2, 91:2, 97:3, 225:3, 127:4}
READ = (1013,565,957,949,1021)
BOUND = 4


def allowed(q,m,n):
    if m==0: return n==0
    if m==1: return (q==7 and n==2) or (q==9 and n==4) or (q==10 and n in (1,3))
    if m in (2,3): return (q==7 and n==4) or (q==8 and n in (1,3))
    return q==7 and n==3


def ranks():
    # Build the union over all representative compulsory+padding transfers.
    snaps=[first_ten(x) for x in range(SIZE)]
    outs={x:set() for x in range(SIZE)}
    for q in range(4,26):
        if q>=7:
            for x,row in enumerate(snaps):
                for _,states in row: outs[x].update(bits(states))
        snaps=[[(w,image(states,0)) for w,states in row] for row in snaps]
    groups=scc(outs)
    comp={x:tuple(h) for h in groups for x in h}
    comp.update({x:(x,) for x in range(SIZE) if x not in comp})
    @lru_cache(None)
    def level(v):
        return max((level(comp[y])+1 for x in v for y in outs[x] if comp[y]!=v),default=0)
    r=[level(comp[x]) for x in range(SIZE)]
    assert max(r)==3
    return r


def generate():
    value=ranks()
    mode=[EX.get(x,0) for x in range(SIZE)]
    entry=[[BOUND]*SIZE for _ in range(10)]
    for x in range(SIZE): entry[2*mode[x]][x]=value[x]
    layers=[entry]
    for j in range(32):
        out=[[BOUND]*SIZE for _ in range(10)]
        c=int(CORE[j]) if j<6 else 0
        for me,row in enumerate(layers[-1]):
            m,e=divmod(me,2)
            expected=(READ[m]>>j)&1 if j<10 else 1
            for x,pot in enumerate(row):
                if pot==BOUND:continue
                actual=c|(x&1)
                new=out[2*m+int(bool(e or actual!=expected))]
                for y in bits(STEPS[c,x]):
                    new[y]=min(new[y],pot)
        layers.append(out)
    assert layers[32]==layers[28]
    for j,layer in enumerate(layers[:32]):
        for me,row in enumerate(layer):
            m,e=divmod(me,2)
            if j<13:continue
            for x,t in enumerate(row):
                assert value[x]<=t
                if value[x]==t: assert e==0 and allowed(j-6,m,mode[x])
    return value,mode,layers[:32]


def emit(path):
    values,modes,layers=generate()
    def packed(data, width):
        return sum(j<<(width*i) for i,j in enumerate(data))
    unique={}
    idx=[]
    for layer in layers:
        row=[]
        for a in layer:
            val=packed([BOUND-v for v in a],3)
            if val not in unique:unique[val]=len(unique)
            row.append(unique[val])
        idx.append(row)
    def table(name,data):
        rows='\n'.join(f'  | {i} => {hex(x)}' for i,x in enumerate(data))
        return f'private def {name} : Nat → Nat\n'+rows+'\n  | _ => 0\n'
    s='private def rankBits : Nat := '+hex(packed(values,2))+'\n'
    s+='private def modeBits : Nat := '+hex(packed(modes,3))+'\n\n'
    s+=table('levels',unique.keys())+'\n'
    # Ten ten-bit indices per phase; max number of different row entries is 320.
    s+=table('lookup', [packed(row,9) for row in idx])
    path.write_text(s)
    return {'phases':32,'modes':5,'bad_values':2,'strip_states':256,
            'distinct_packed_potential_rows':len(unique),'max_rank':max(values),
            'repeat_phase':[28,32],'transition_checks':32*5*2*256*2}

if __name__=='__main__':
    print(json.dumps(emit(Path(__file__).with_name('gap_tables.inc')),indent=2))
