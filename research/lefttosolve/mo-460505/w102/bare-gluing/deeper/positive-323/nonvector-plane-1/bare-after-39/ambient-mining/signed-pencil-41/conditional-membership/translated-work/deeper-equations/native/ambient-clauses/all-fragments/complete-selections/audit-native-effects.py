"""Replay a reproducible sample of the 32-fragment signed incidence effect index."""
from array import array
from hashlib import sha256
from pathlib import Path
import json,struct,sys
N=2187;F=3481
def plus(a,b):
    return sum(((a//p+b//p)%3)*p for p in (1,3,9,27,81,243,729))
neg=[plus(i,i) for i in range(N)]
def rep(v):return min(v,neg[v])
def arms(d,t):return {d,rep(plus(d,t)),rep(plus(neg[d],t))}
def main():
    work=Path(sys.argv[1]);effect_path=Path(sys.argv[2]);out=Path(sys.argv[3])
    raw=(work/'export.groups').read_bytes();flags=(work/'physical-6118.bin').read_bytes()
    assert sha256(raw).hexdigest()=='ddfe403b4d391148c762bff80bbf104763f29bb373b1ca7c0f6cd0f404781a93'
    assert sha256(flags).hexdigest()=='6118b3248ead3ff9804931b764cefa738409f2d417ba3339c8508da0816971ea'
    ledger=array('I');ledger.frombytes(raw)
    if sys.byteorder!='little':ledger.byteswap()
    del raw
    truth=bytearray(len(flags))
    for k,v in zip(ledger,flags):truth[k]|=v
    assert 3 not in truth
    anchors=[(i//N,i%N) for i,v in enumerate(flags[:32*N]) if v==1];assert len(anchors)==250
    original=(work/'native.bin').read_bytes()
    assert sha256(original).hexdigest()=='1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5'
    all_families=set()
    for _,__,*parts in struct.iter_unpack('<BH'+'HH'*13,original):
        for d,t in zip(parts[::2],parts[1::2]):all_families.add(min(arms(d,t))*N+t)
    keys=sorted(all_families);assert len(keys)==33994
    sample=sorted(set(keys[::1259])|{30746,590506});replayed={k:{} for k in sample}
    for k,entries in replayed.items():
        d,t=divmod(k,N)
        # Generate an unordered physical line from either orientation on each of its signed axes.
        for f,x in anchors:
            lines=set()
            for b in arms(d,t):
                for u in (b,neg[b]):
                    y=plus(x,u);z=plus(t,neg[plus(y,x)]);assert len({x,y,z})==3
                    lines.add(tuple(sorted([y,z])))
            for y,z in lines:
                p,q=ledger[f*N+y],ledger[f*N+z];a,b=truth[p],truth[q]
                if a and b and a!=b:entries[F*N]=3
                elif a and not b:entries[q]=entries.get(q,0)|a
                elif b and not a:entries[p]=entries.get(p,0)|b
    seen={k:{} for k in sample};sha=sha256();count=0;prev=(-1,-1)
    with effect_path.open('rb') as src:
        while chunk:=src.read(12*65536):
            sha.update(chunk)
            for k,c,v in struct.iter_unpack('<III',chunk):
                assert (k,c)>prev and k in all_families and 0<=c<=F*N and v in (1,2,3)
                prev=k,c;count+=1
                if k in seen:seen[k][c]=v
    assert count==3736343 and seen==replayed
    assert seen[30746][2201]&1 and seen[590506][2201]&2
    record={'status':'verified-sampled-physical-polarity-index','specimen':323,'native_signed_families':len(keys),'old_positive_anchors':len(anchors),'fragment_range':[0,32],'indexed_family_class_pairs':count,'index_sha256':sha.hexdigest(),'selected_canonical_family_ids':sample,'all_selected_families_exactly_replayed':len(sample),'replayed_polarity_tuples':sum(map(len,replayed.values())),'example_opposite_polarities':[[30746,2201,seen[30746][2201]],[590506,2201,seen[590506][2201]]]}
    out.write_text(json.dumps(record,separators=(',',':'))+'\n');print(json.dumps(record),flush=True)
if __name__=='__main__':main()
