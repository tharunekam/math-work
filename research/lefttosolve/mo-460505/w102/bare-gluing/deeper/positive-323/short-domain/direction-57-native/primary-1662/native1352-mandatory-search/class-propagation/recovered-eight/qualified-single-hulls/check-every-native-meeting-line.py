"""Exhaust the 8 oriented long signed orbits on each line of PG(6,3).

If an orbit support contains any of the four nonshort directions of an original
Bose support, its required vector host must equal the native host of that
support. One physical signed table must serve every such mark simultaneously.
"""
import argparse,base64,collections,hashlib,itertools,json,struct,zlib
from pathlib import Path
from importlib.machinery import SourceFileLoader
b=Path(__file__).resolve().parent
g=SourceFileLoader('proj',str(b/'project-boundary.py')).load_module()
def main():
    rec=json.loads((b/'native-after-single-hulls.json').read_bytes()); mask=zlib.decompress(base64.b64decode(rec['bitmask_zlib_base64'])); active=zlib.decompress(base64.b64decode(rec['native_zlib_base64']))
    assert g.digest(mask)==rec['bitmask_sha256'] and g.digest(active)==rec['native_sha256']
    bare=dict(tuple(map(int,l.split())) for l in (b.parent/'classes/bare.txt').read_bytes().splitlines())
    cat=[None]*36; owners=collections.defaultdict(set); previous=[]
    block=(b.parent/'classes/rows.bin').read_bytes()
    assert g.digest(block)=='1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5'
    table_ids={}; tables=collections.defaultdict(lambda:collections.defaultdict(set)); bank=[[] for _ in range(36)]; orig_d={}
    for m,j,*v in struct.iter_unpack('<BH26H',block):
        if not g.masked(active,8192*m+j):continue
        cells=tuple(zip(v[::2],v[1::2])); literal=g.signed_families(cells)
        signatures=table_ids.setdefault(cells,len(table_ids))
        bank[m].append((j,signatures,literal))
        for k in literal:tables[m][k].add(signatures)
        cands=[(q,t) for q,t in cells if t and bare.get(q)==t]
        if len(cands)==3 and len({t for _,t in cands})==1:
            line={q for q,_ in cands}|{g.rep[cands[0][1]]}
            if cat[m] is not None:assert cat[m]==line
            cat[m]=line;orig_d[m]=cands
    for m,line in enumerate(cat):
        assert len(line)==4;assert len(bank[m])==rec['signed_counts'][m]
        for q in line:owners[q].add(m)
    all_lines=0;families=0;cases=collections.Counter();reject=[];out=bytearray(mask)
    for i,x in enumerate(g.dirs):
        for y in g.dirs[i+1:]:
            line=sorted([x,y,g.rep[g.add(x,y)],g.rep[g.add(x,g.neg[y])]])
            if [x,y]!=line[:2]:continue
            all_lines+=1
            affected=set().union(*(owners[q] for q in line))
            for h in line:
                arms=[q for q in line if q!=h];d=arms[0]
                for t in (h,g.neg[h]):
                    assert {d,g.rep[g.add(d,t)],g.rep[g.add(d,g.neg[t])]}==set(arms)
                    k=d*g.N+t;families+=1
                    if g.masked(mask,k):continue
                    if any(q in bare and bare[q]!=t for q in arms) or bare.get(h)==0:continue
                    cases[len(affected)]+=1
                    if not affected:continue
                    by={m:tables[m].get(k,set()) for m in affected}
                    common=set.intersection(*by.values())
                    if common:continue
                    tips={str(m):len(t) for m,t in sorted(by.items())}
                    reject.append([k,tips])
                    for q in arms:
                        idx=q*g.N+t
                        assert not g.masked(out,idx)
                        out[idx//8]|=1<<(idx%8)
    assert all_lines==99463 and families==795704
    payload=dict(condition='D393=1865, equivalently original native 7#1352',signed_input=g.digest(mask),native_ids_sha256=g.digest(active),native_marks={m:dict(support=sorted(v),original_signed_cells=orig_d[m]) for m,v in enumerate(cat)},PG6_lines=all_lines,oriented_long_families=families,eligible_by_compulsory_mark_count=dict(cases),signed_exclusions=reject,additional_physical_cells=len(reject)*3,updated_cells=sum(x.bit_count() for x in out),bitmask_sha256=g.digest(out),bitmask_zlib_base64=base64.b64encode(zlib.compress(out,9)).decode())
    (b/'all-native-meeting-lines.json').write_text(json.dumps(payload,separators=(',',':'))+'\n')
    print('rejected',len(reject),'new',payload['updated_cells'],'shape',cases)
if __name__=='__main__':main()
